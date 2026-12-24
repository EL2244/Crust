import MoulinTables.Proof.Wire.Ends.Relay.Send
import MoulinTables.Proof.Wire.Sums

/-! # The relation between the two sides, and the calls that pass on -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinCores.Wire.Relay (both byG)
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

/-- The sums of Commit. -/
def sumsOf (μ : Vec 5 Fq) (y : p.Party → Pair) (a : Name) : Vec 5 Fq × Vec 6 Fq :=
  (fun i => ∑ j ∈ p.wide a i \ C, ((y j).1 i : Fq) - μ i, fun i => ∑ j ∈ p.narrow a i \ C, ((y j).2 i : Fq) + key.1.2.app μ i)
/-- The board, the notes of the translator and the book of the ideal steps follow one desk. -/
structure Tied (s : State R) (Bd : Board R) (M : Notes R) (B : Book p) : Prop where
  inv : Inv C g key s Bd
  book : ∃ ρ, s.desk.book = swap B ρ ∧ Same ρ B.records
  sound : B.Sound C C'
  alike : Alike Bd.toNotes M
  known : Known g C key B s.vault M rest
  sums : ∀ a ∈ B.committed, .attempt a ∈ B.made ∧ M.sums a = sumsOf C key (s.vault.nonces a).mask (s.noise a) a
def Rel (s : Left R) (t : Right R) : Prop :=
  t.1.1 = s.1.desk ∧ t.2.1 = s.2.2.1 ∧ t.2.2.2 = s.1.vault ∧ Tied g C C' key s.1 s.2.1 t.1.2 t.2.2.1

theorem relay_call {W : Desk R} {x} (hx : W.Admits x) (named M) : relay C C' Q (.call x named) (W, M) = pass (.inr x) >>= fun r' =>
    copy C Q C' x r' W.book >>= fun o => let r := if Late x then o.1 else r'; let n := W.note named o.2 x r
      n.2.elim (pure ((r, none), n.1, M)) fun m =>
        (fun u => ((r, some ⟨m.2.1, u.1⟩), n.1, u.2)) <$> relaySend C C' (n.1.setting m.2.2) (M.learn x r' m.2.1) m.1 m.2.1 := by
  rw [relay, if_pos hx]
  refine congrArg _ (funext fun r' => congrArg _ (funext fun ⟨r, B⟩ => ?_))
  dsimp only
  rcases (W.note named B x (if Late x then r else r')).2 with _ | ⟨j, l, c⟩
  · rfl
  · simp only [Option.elim, relaySend, _root_.map_bind, Functor.map_map]
    refine congrArg _ (funext fun ⟨u, M⟩ => ?_)
    cases l <;> rfl
theorem note_book (W : Desk R) (named B x r) : (W.note named B x r).1.book = B := by cases x <;> first | rfl | (cases r <;> rfl)
theorem learn_alike {M M' : Notes R} (m : Alike M M') (x r l) : Alike M (M'.learn x r l) ∧ (M'.learn x r l).sums = M'.sums := by
  unfold Notes.learn; split <;> exact ⟨⟨m.who, m.sent, m.points, m.passed, m.set⟩, rfl⟩

variable {g C C' Q key} (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) {s : State R} {Bd : Board R} {M : Notes R} {B B' : Book p} {V' : Vault p}
  (t : Tied g C C' key s Bd M B)
include t
theorem Tied.keyed : ∀ k ∈ B.key, k = key.pub := by obtain ⟨ρ, e, -⟩ := t.book; have := t.inv.1.keyed; rwa [e] at this
theorem Tied.kept {x r} (go : Goes g key (Vault.answer key) C C' Q B s.vault x r B' V') (hx : ∀ a u, x ≠ .commit a u) {M' : Notes R} (e : M'.sums = M.sums) :
    ∀ a ∈ B'.committed, .attempt a ∈ B'.made ∧ M'.sums a = sumsOf C key (V'.nonces a).mask (s.noise a) a := fun a h => by
  obtain ⟨f₁, f₂, -, f₃⟩ := goes_keeps go
  obtain ⟨u, w⟩ := t.sums a (f₃ hx ▸ h)
  exact ⟨f₁ u, by rw [e, w, f₂.nonces a u]⟩
include ok hC hf
/-- The message that an admitted call sends. -/
theorem Tied.send {x r r' named ρ j l cs} (go : Goes g key (Vault.answer key) C C' Q B s.vault x r B' V') (sp : Shape x r r')
    (hn : (s.desk.note named (swap B' ρ) x r').2 = some (j, l, cs)) {W : Desk R} (hW : W.book = swap B' ρ)
    (k' : Kept C g key { s with desk := W, vault := V', body := bodies s.body j l }) (T) :
    Coupled (Sent g C C' key B' V' (M.learn x r l) j l) 1 0
      (lawWith (both Table.law (byG g)) (lockSend C C' j l (jobOf key W V' s.noise cs l) Bd.toNotes) (T, ()))
      (lawWith (above g C C' Q key) (relaySend C C' (W.setting cs) (M.learn x r l) j l) (T, B', V')) := by
  have h' := goes_sound ok hC hf t.sound go
  have qt (q) := goes_quiet t.sound go q t.known
  obtain ⟨ρ₀, e₀, -⟩ := t.book
  have fl := t.inv.2; have kp := t.inv.1
  have wl (i u) : i ∈ M.who (.list u) ↔ u.base ∈ B.called i := by rw [← t.alike.who, fl.lists, e₀]; rfl
  have ws (i u) : i ∈ M.who (.step u) → u ∈ B.called i := by rw [← t.alike.who, fl.steps, e₀]; exact fun e => e.2
  have ch : Chain B' := by have := chain_of k'; rwa [show _ = swap B' ρ from hW] at this
  cases x with
  | list i u =>
    obtain ⟨r', rfl⟩ : ∃ a, r' = some a := by cases r' with | none => cases hn | some a => exact ⟨a, rfl⟩
    cases hn
    have ag : (jobOf key W V' s.noise [] (.list u)).setting.named (.coin u.coin) = (W.setting []).named (.coin u.coin) := if_pos (.inl rfl)
    cases go with
    | refused => cases sp.1 rfl
    | list a b =>
      refine send_idle (fun _ e => by cases e) t.alike (msg_list C C' ag (notes_alike C _ t.alike _) fun e => (b fun k hk => (listed_called ..).2 ?_).elim) h'
        (qt id) (fun _ e => by cases e) T
      exact (Classical.em (k = j)).imp (⟨·, rfl⟩) fun n => (wl ..).1 (e (mem_erase.2 ⟨n, hk⟩))
    | complete a b c =>
      obtain rfl := (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 c)).1
      have al := (learn_alike t.alike (.list j u) (some (some (s.vault.coins u.coin))) (.list u)).1
      exact send_idle (fun _ e => by cases e) al (msg_list C C' ag (notes_alike C _ al _) fun _ => (update_self ..).trans (by simp only [Notes.learn, update_self]; rfl)) h'
        (t.known.complete ok hC hf t.sound a b _) (fun _ e => by cases e) T
  | step i n toss reply more =>
    obtain ⟨r', rfl⟩ : ∃ a, r' = some a := by cases r' with | none => cases hn | some a => exact ⟨a, rfl⟩
    have sends {o chals} (B'' : Book p) (e : B''.lists = (B.stepped i n o toss reply more chals).lists)
        (hn : (s.desk.note named (swap B'' ρ) (.step i n toss reply more) (some r')).2 = some (j, l, cs)) :
        j = i ∧ l = .step (next o toss reply more) ∧ cs = o.chals ++ chals := by
      replace hn : (B''.lists i n).map _ = _ := hn
      rw [e, Book.stepped, send_lists, if_pos ⟨rfl, rfl⟩] at hn
      cases hn; exact ⟨rfl, rfl, rfl⟩
    have ag {o chals} (e : ((next o toss reply more).list.signers \ C).erase i ⊆ M.who (.step (next o toss reply more))) :
        (B.stepped i n o toss reply more chals).Agreed C (next o toss reply more) := fun k hk => (stepped_called ..).2
      ((Classical.em (k = i)).imp (⟨·, rfl⟩) fun n => ws _ _ (e (mem_erase.2 ⟨n, hk⟩)))
    cases go with
    | refused | shut => cases sp.1 rfl
    | @step _ _ _ _ _ o chals _ ho hd gr hc pk no =>
      obtain ⟨rfl, rfl, rfl⟩ := sends _ rfl hn
      have sh : (next o toss reply more).total ≤ o.view.list.positions.length := by rw [total_next, ← (t.sound.opened _ _ _ ho).2.2.1]; exact hd.2.1
      have na (e) : False := no.elim (fun u => by
        obtain ⟨oc, oi, -⟩ := t.sound.opened _ _ _ ho
        obtain ⟨r, a, -⟩ := t.sound.complete o.view.list (t.sound.called _ _ oc).2.2.1 fun k e' =>
          (t.sound.called k _ (agreed_before t.sound ho hd hc (ag e) k e')).2.2.2.1
        rw [oi, u] at a; cases a) fun u => u (ag e)
      exact send_idle (fun _ e => by cases e; exact job_agree sh) t.alike
        (msg_step C C' (job_agree sh) (notes_alike C _ t.alike _) fun e => (na e).elim) h'
        (qt id) (fun _ e u => by cases e; exact na (subset_insert_iff.1 u)) T
    | @masks _ _ _ _ _ o chals _ r D ho hd gr hc pk hr ha hD =>
      obtain ⟨rfl, rfl, rfl⟩ := sends _ rfl hn
      obtain ⟨oc, oi, ol, -⟩ := t.sound.opened _ _ _ ho
      obtain ⟨os, oh, ov, -⟩ := t.sound.called _ _ oc
      set v := next o toss reply more
      have sh : v.total ≤ v.list.positions.length := by rw [total_next, ← ol]; exact hd.2.1
      obtain ⟨-, -, mx₀, -, os₀, -⟩ := kp.lists j n o (by rw [e₀]; exact ho)
      have fl₀ := (kp.called j o.view (by rw [e₀]; exact oc)).2.2.2.2.2.2.2.2.2.2.1
      rw [e₀] at mx₀
      have ch₀ : Chain B := by have := chain_of kp; rwa [e₀] at this
      have dD : D = ((new o more).zip chals).map fun x => number key V' x.1 x.2 := by
        clear hn sends k' h' ch hW sp qt
        generalize (new o more).zip chals = xs at hD
        induction hD with
        | nil => rfl
        | cons a _ ih => exact congrArg₂ _ (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 a)).1 ih
      have kn := t.known.masks ok hC hf t.sound ho hd hc hr ha ch₀ mx₀ os₀ fl₀ gr pk dD
      obtain ⟨-, -, mx, pk', -⟩ := k'.lists j n ⟨v, o.chals ++ chals, o.chals.length⟩ (by
        rw [show _ = swap _ ρ from hW]; exact (send_lists ..).trans (if_pos ⟨rfl, rfl⟩))
      rw [show _ = swap _ ρ from hW, ← oi] at mx
      have hj : j ∈ v.list.signers \ C := mem_sdiff.2 ⟨os, oh⟩
      rw [← oi] at kn
      have al := (learn_alike t.alike (.step j n toss reply more) (some (some D)) (.step v)).1
      have hk : B.key ≠ none := by have := (kp.marks j _ ((kp.called j o.view (by rw [e₀]; exact oc)).2.2.2.2.2.1 _ (.inl rfl))).2.2.2.2; rwa [e₀] at this
      subst oi
      refine send_walk hj pk' sh ov.2.2.2.1 al (msg_step C C' (job_agree sh) (notes_alike C _ al _) fun _ => ?_) h' hk ch ha mx kn (fun k hk => ?_) T
      · obtain ⟨r₁, -, rl, b⟩ := kn.at h' ch hj ha mx
        refine ⟨(update_self ..).trans (by rw [← rl]; exact (b.toss.2.trans b.toss.1).symm), fun i hi => ?_⟩
        have lt : i < v.total := hi.elim (·.2) fun e => e.2.trans_le (done_total v)
        have hx := List.getElem?_eq_getElem (lt.trans_le sh)
        have hy := List.getElem?_eq_getElem (show i < r₁.masks.length from b.total ▸ lt)
        have hx' := (congrArg (·.positions[i]?) rl).trans hx
        obtain ⟨c₁, c₂, -⟩ := b.masks i _ _ hx' hy
        rw [Sums.notes_mask _ _ (v := v) ov.2.2.2.2 (lt.trans_le sh), job_number hx, b.chal pk' hx' hy lt, position_at hx, ← c₁]
        exact c₂.symm
      · rcases (stepped_called ..).1 (ha k hk) with ⟨rfl, -⟩ | e
        · exact mem_insert_self ..
        · exact mem_insert_of_mem (by rw [← al.who, fl.steps, e₀]; exact ⟨by simp [v], e⟩)
  | hold => cases hn
  | _ => first | cases hn | (cases r' <;> cases hn)

end MoulinTables.Wire.Ends.Relay
