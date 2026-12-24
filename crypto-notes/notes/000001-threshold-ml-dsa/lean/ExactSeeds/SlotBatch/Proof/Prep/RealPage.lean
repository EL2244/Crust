import ExactSeeds.SlotBatch.Proof.Prep.RealSide
/-! # The simulator's code in parts, and changes of one page -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Sim
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Dealing B} {K : Link G Δ} {X : G.Profile} {L : Reading G N} {A : Mat}
  {M : G.Program → G.Matching} {t : St K}
theorem adversary_side (g : Given X M K L A) (h : Good X L A t) {c : G.Adv} (hc : (∃ k, c = .fix k) ∨ c = .points ∨ ∃ i n, c = .go i n) :
    (∀ hid, adversary M c (t.dress hid) = (fun r => (r.1, (t.side r.2).dress hid)) <$> adversary M c t.s) ∧
    Leaves (fun r => Good X L A (t.side r.2) ∧ (t.side r.2).coord L A = t.coord L A) (adversary M c t.s) := by
  have i := h.1
  rcases hc with ⟨k, rfl⟩ | rfl | ⟨j, n, rfl⟩
  · cases e : t.s.known with
    | some k' =>
      have same : some (t.s.known.getD k) = t.s.known := by rw [e]; rfl
      refine ⟨fun hid => congrArg (fun s => pure ((), s)) ?_, ?_⟩
      · show ({ t.dress hid with known := some (t.s.known.getD k) } : G.Func) =
          (t.side { t.s with known := some (t.s.known.getD k) }).dress hid
        rw [same]; rfl
      show _ ∧ _
      rw [same]; exact ⟨h, rfl⟩
    | none =>
      have r (rid) : t.s.records rid = none := by
        by_contra c
        obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.1 c
        simpa [e] using (i.record rid R hR).known
      have b (rid) : t.book rid = none := by
        by_contra c
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 c
        simpa [r] using i.booked rid y hy
      refine ⟨fun hid => congrArg (fun s => pure ((), s)) ?_, ⟨⟨fun j a => ⟨(i.salt j a).1, rfl⟩, fun rid R a => by simp [St.side, r] at a,
        i.made, i.store, i.joining, i.going, i.went, i.booked, i.values⟩, fun rid y _ a => by simp [St.side, b] at a⟩,
        funext fun rid => by simp only [St.coord, St.side, b]⟩
      simp only [St.dress, St.side, b, Option.elim]
  · exact ⟨fun _ => rfl, h, rfl⟩
  · refine ⟨fun hid => congrArg (fun s => pure ((), s)) ?_, ?_⟩
    · rw [show (t.dress hid).stand = t.s.stand from rfl]
      cases t.s.stand j n
      case joined rid =>
        have := dress_view i hid rid
        dsimp only
        cases a : (t.dress hid).records rid <;> cases b : t.s.records rid <;> rw [a, b] at this
        · rfl
        · cases this
        · cases this
        obtain ⟨-, e₁, e₂, -⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa using this
        dsimp only
        rw [apply_ite fun s => (t.side s).dress hid]
        exact if_congr (by unfold Setting.Record.Joined; rw [e₁, e₂]) (by rw [e₁]; rfl) rfl
      all_goals rfl
    · show _ ∧ _
      dsimp only
      split
      next rid e =>
        split
        next R hR =>
          split_ifs with J
          · refine h.keep rfl rfl rfl i.salt rfl i.store (fun j' n' m a => ?_) (fun j' n' m r a => ?_) fun j' n' y a => ?_
            · rcases put_cases a with ⟨-, -, a⟩ | a
              exacts [(nomatch a), i.joining _ _ _ a]
            · rcases put_cases a with ⟨u, -, w⟩ | w
              · cases w; exact ⟨u ▸ i.joining _ _ _ e, R, hR, J⟩
              · exact i.going _ _ _ _ w
            · rcases put_cases a with ⟨-, -, w⟩ | w
              · cases w; exact ((i.record rid R hR).plain g).1.plain
              · exact i.went _ _ _ w
          · exact ⟨h, rfl⟩
        exact ⟨h, rfl⟩
      exact ⟨h, rfl⟩

section Parts
variable (K L A M) (s : G.Func) (c : G.Adv) (book : G.Dg → Option (Page K))
def play : Acts (G := G) Δ (Adv.Ans G c × G.Func) := (adversary M c (mix s book)).via fun z => call (R := Ask.Ans) (.hash z)
variable (Δ) in
def verdict (s' : G.Func) (first : Acts (G := G) Δ Unit) : Acts (G := G) Δ Unit := match c with
  | .enter i n .. => if s'.stand i n = s.stand i n then pure () else call (R := Ask.Ans) (.take i n)
  | .judge i n o => match s'.stand i n, o with
    | .passed out, some (g, _, _, y) => do first; call (R := Ask.Ans) (.judge i n (some (g, out.shown, y)))
    | _, _ => call (R := Ask.Ans) (.judge i n none)
  | _ => pure ()
def tail {α : Type} (rid : G.Dg) (a : α) (y : Page K) : Acts (G := G) Δ (α × (G.Dg → Option (Page K))) :=
  (if ¬ Ties (y.note K L A s rid) ∧ !y.mended then mends K L A s rid y else pure y) >>= fun y => pure (a, update book rid (some y))
def played (rid : G.Dg) (y : Page K) : Acts (G := G) Δ (Adv.Ans G c × (G.Dg → Option (Page K))) :=
  play K M s c (update book rid (some y)) >>= fun r =>
    let y' : Page K := { y with R := (r.2.records rid).getD y.R }
    verdict Δ s c r.2 (if y'.drawn then pure () else draws K L A s rid y') >>= fun _ =>
      tail K L A s book rid r.1 { y' with drawn := y'.drawn || y'.R.first.isSome }
def paged (rid : G.Dg) (y : Page K) : Acts (G := G) Δ (Adv.Ans G c × (G.Dg → Option (Page K))) :=
  (if c = .spoil rid ∧ y.R.first = none ∧ !y.mended then mends K L A s rid y else pure y) >>= played K L A M s c book rid
def body : Acts (G := G) Δ (Adv.Ans G c × (G.Dg → Option (Page K))) :=
  match (about s c).bind fun rid => (s.records rid).bind fun R => if R.Joined then some (rid, R) else none with
  | none => play K M s c book >>= fun r => verdict Δ s c r.2 (pure ()) >>= fun _ => pure (r.1, book)
  | some (rid, R) => (book rid).elim (sample (opens K L A s rid R)) pure >>= paged K L A M s c book rid
/-- The calls on which the simulator plays the functionality. -/
def Plays : G.Adv → Prop | .name .. | .show .. | .enter .. | .spoil _ | .judge .. => True | _ => False
theorem simulator_eq (h : Plays c) : simulator K L A M c book = call (R := Ask.Ans) .look >>= fun s => body K L A M s c book := by
  cases c
  all_goals first | exact h.elim | skip
  all_goals
    refine congrArg (call (R := Ask.Ans) .look >>= ·) (funext fun s => ?_)
    unfold body
    dsimp only
    split <;> rename_i e <;> rw [e]
    · rfl
    · refine congrArg _ (funext fun y => ?_)
      unfold paged
      split_ifs <;> refine congrArg _ (funext fun y => congrArg _ (funext fun r => congrArg _ (funext fun _ => ?_))) <;>
        unfold tail <;> split_ifs <;> rfl
end Parts
theorem play_pure {s c book a} (h : adversary M c (mix s book) = pure a) : play K M s c book = pure a := by rw [play, h]; rfl

variable {rid : G.Dg} {y : Page K} {R : G.Record}
theorem set_self (hy : t.book rid = some y) : t.set rid y = t := by rw [St.set, ← hy, update_eq_self]
theorem rests_set {S} (h : Rests L A t S) {t' : St K} {y' R'} (book : t'.book = update t.book rid (some y'))
    (s : t'.s = t.s.note rid R') : Rests L A t' fun n => S n ∨ n = rid := fun n z c e => by
  rw [book, update_of_ne fun a => c (.inr a)] at e
  have := h n z (fun a => c (.inl a)) e
  rw [s]; exact this
theorem rests_done {t : St K} (h : Rests L A t fun n => False ∨ n = rid) (hy : t.book rid = some y) (e : Settled L A t.s rid y) :
    Rests L A t fun _ => False := fun n z _ a => by
  by_cases c : n = rid
  · subst c; rwa [Option.some.inj (a.symm.trans hy)]
  · exact h n z (by simpa using c) a
/-- A change of what the simulator has noted in a page. -/
theorem Inv.noted (h : Inv X L A t) (hy : t.book rid = some y) (hR : t.s.records rid = some R) {a b c d e f}
    (kept : Kept { y.R with named := a, stage := b, given := c, terms := d, own := e, spoiled := f }
      (pick y.a (t.s.streams y.R.req.prog rid)))
    (still : y.drawn = true → y.mended = false → a = y.R.named ∧ b = y.R.stage) :
    let t' := t.set rid { y with R := { y.R with named := a, stage := b, given := c, terms := d, own := e, spoiled := f } }
    Inv X L A t' ∧ t'.coord L A = t.coord L A := by
  have r := h.record rid R hR
  have p := r.page y hy
  refine ⟨h.at rfl (note_self hR).symm (fun _ _ => rfl) (fun _ _ => rfl) p.joined ⟨r.known, r.parse, r.car, r.las, r.terms, r.own,
    r.stage, fun a => by simp [St.set] at a, fun y' e => ?_⟩, funext fun n => ?_⟩
  · obtain rfl := Option.some.inj ((update_self rid _ t.book).symm.trans e)
    refine ⟨p.x, p.req, p.first, p.las, p.joined, p.opened, p.fake, kept, p.priv, p.fresh, p.live, fun u v => ?_, p.mended⟩
    obtain ⟨rfl, rfl⟩ := still u v
    exact p.passed u v
  · by_cases c : n = rid
    · simp only [St.coord, St.set, c, update_self, hy, hR]; rfl
    · exact coord_other (t' := t.set rid _) rfl (note_self hR).symm (fun _ _ => rfl) c
theorem dress_set (hR : t.s.records rid = some R) (y' : Page K) (hid) :
    (t.set rid y').dress hid = (t.dress hid).note rid (truly y'.R R (pick (hid rid) (t.s.streams y'.R.req.prog rid))) := by
  refine congrArg (fun r => ({ t.s with hid := hid, records := r } : G.Func)) (funext fun n => ?_)
  by_cases c : n = rid
  · simp only [St.set, c, update_self, hR]; rfl
  · rw [update_of_ne c]; exact records_other (t' := t.set rid y') rfl (note_self hR).symm c hid
/-- The end of a call: a page with a false tie is mended. -/
theorem tail_step (g : Given X M K L A) {α : Type} {F F'} (hF : Agree (K := K) (α := α) X L A F F') (T) (a : α) {book b} (h : Inv X L A t)
    (rest : Rests L A t fun n => False ∨ n = rid) (hb : t.book = update book rid (some y)) (hR : t.s.records rid = some R)
    (k : b.known = t.s.known) (m : y.mended = true → y.R.spoiled ∨ ¬ Ties (y.note K L A t.s rid))
    (d : y.mended = false → y.drawn = true → Ties (y.note K L A t.s rid) ∧ y.R.first ≠ none) :
    t.mean L A (fun s => F (a, s, T)) =
      mean (lawWith (below' M L A Δ) (tail K L A b book rid a y) ((t.s, t.v), T)) fun r => F' (r.1.1, r.1.2, r.2) := by
  have hy : t.book rid = some y := by rw [hb, update_self]
  rw [tail, note_eq (h.record rid R hR).known k]
  split_ifs with c
  · have e : y.mended = false := by simpa using c.2
    refine step_mend g h hy hR (by by_contra n; exact c.1 (d e (by simpa using n)).1) k _ T _ _ fun t' y' i s bk u v _ => ?_
    rw [mean_lawWith_pure, show update book rid (some y') = t'.book by rw [bk, hb, update_idem]]
    refine hF a t' T ⟨i, rests_done (fun n z c => rests_set rest bk s n z (by simpa using c)) (by rw [bk, update_self]) ?_⟩
    rw [Settled, if_pos u, s]
    exact .inr (v ▸ c.1 :)
  · rw [pure_bind, mean_lawWith_pure, ← hb]
    refine hF a t T ⟨h, rests_done rest hy ?_⟩
    unfold Settled
    split_ifs with e
    · exact m e
    · exact ⟨by_contra fun n => c ⟨n, by simpa using e⟩, fun u => (d (by simpa using e) u).2⟩
end ExactSeeds.SlotBatch.Prep.Proof.Sim
