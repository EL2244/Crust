import Flurry.Proof.DealHooks
import Flurry.Proof.BaseRun
import Common.MLDSA
import Common.Tools.Mean
import Common.Oracle
import Common.Basic
import Common.Dist
import Common.Prog
import Common.Laws
/-! # Dealing: Answer may read the copies of the streams that Offer and Open kept -/
noncomputable section
open Common
namespace Flurry.Deal
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} {g : Oracle G} {m : Mem G} {I : Mem G → Prop}

abbrev Points (G : Setting) := ℕ → Party G → Share
abbrev Pieces (G : Setting) := Dig → Party G → (Party G → Share) × Pair
/-- The points of each offer, and the pieces of each Open, give the streams at honest parties once L s1 is added. -/
def Copies (g : Oracle G) (m : Mem G) (X : ℕ → Pair) (P : Points G) (Q : Pieces G) : Prop :=
  (∀ o a, m.offers o = some a → ∀ j ∉ G.C, P o j + line G.C j • modq (X o).1 = cell g a.grp a.i j a.sent.1) ∧
  ∀ e ∈ m.opened, ∀ j ∉ G.C,
    (Q e.2.1 e.1).1 j + line G.C j • modq (Q e.2.1 e.1).2.1 = cell g e.2.2.grp e.1 j (e.2.2.ds e.1)
def Rel (g : Oracle G) (m : Mem G) (s t : Mid G) : Prop := ∃ P Q, t = reset P Q s ∧ Copies g m s.x P Q
def Twice (_ : Mem G) (s : Mid G) : Prop := ¬ s.fresh.Nodup

/-- A part that ignores points and pieces, and after which the offers and Opens are as before. -/
theorem hook_same {ok} {Pre : Mid G → Mid G → Prop} {p p' : MidAct G α} {m0 : Mem G} {e : α → Mem G} (hm : m.Inv)
    (hp : ∀ X P Q, Copies g m X P Q → Follows g (reset P Q) p p') (hw : ∀ K0, Holds ok (Grown K0 m.next) p)
    (he : ∀ r : Option α, (r.elim m0 e).offers = m.offers ∧ (r.elim m0 e).opened = m.opened)
    (pre : ∀ s t, Pre s t → Rel g m s t) : Hook g g I (Rel g) Twice Pre p p' m0 e := by
  intro s t hst F F' _ hF
  obtain ⟨P, Q, rfl, hc⟩ := pre s t hst
  rw [(hp _ P Q hc).run s, mean_map]
  refine mean_mono _ fun r hr => hF _ _ _ ⟨P, Q, rfl, fun o a ha j hj => ?_, fun x hx => hc.2 x ((he r.1).2 ▸ hx)⟩
  rw [(he r.1).1] at ha
  rw [(fx_leaves g ((hw s).run s (.refl ..)).leaves r hr).2 o (hm.offers o a ha).1.ne]
  exact hc.1 o a ha j hj

/-! ## Answer -/
theorem Follows.known {σ τ Z : Type} {V : Z → Type} {g : (z : Z) → V z} {u : σ → τ} {q : Act σ V α} {f : α → Act σ V β}
    {p' : Act τ V β} {v : α} (h : ∀ s, Common.fixed g (q.run s) = .pure (some v, s)) (hf : Follows g u (f v) p') :
    Follows g u (q >>= f) p' := ⟨fun s => by rw [act_run_bind, fx_bind, h, PMF.pure_bind]; exact hf.run s⟩
theorem fixed_hidden {i j : Party G} (hj : j ∉ G.C) (grp a b d) (s : Mid G) :
    Common.fixed g ((byPair m i j (.deal grp a b d) : MidAct G Share).run s) =
      .pure (some (cellAt g (min i j) (max i j) grp a b d), s) := by
  simp only [byPair, if_neg hj, up_run, fx_map]; exact PMF.pure_map _ _
/-- The honest makers of the key of a bound token have opened the offers that the key names. -/
theorem listed_opened (hm : m.Inv) {τ a ct k} (ha : m.tokens τ = some a) (hc : a.bound = some ct)
    (hk : m.keys a.key = some k) : k.i ∉ G.C ∧ ∀ j ∈ k.D \ G.C, ∃ e, (j, k.kid, e) ∈ m.opened ∧ e.grp = k.grp ∧
      e.ds j = k.ds j := by
  obtain ⟨-, k', hk', hb⟩ := hm.tokens τ a ha
  obtain rfl : k' = k := Option.some_injective _ (hk'.symm.trans hk)
  obtain ⟨hkid, -, -, -, -, ⟨r, msg, hr⟩, -⟩ := hb ct hc
  obtain ⟨h1, -, -, -, -, ⟨grp, ds, hf⟩, hw⟩ := hm.revealed.2 _ _ _ _ hr
  obtain ⟨-, hi, -, -, -, -, ⟨e, he, hg, -⟩, -⟩ := hm.keys _ _ hk
  obtain ⟨e', he', hg'⟩ := hm.finished _ _ _ _ hf
  rw [← h1, hkid] at he' hw
  obtain rfl : e' = e := hm.opened.2.2.1 _ he' _ he rfl
  refine ⟨hi, fun j hj => ?_⟩
  obtain ⟨e₂, h₂⟩ := hw j (by rw [← hg'.2.1, hg.2.1]; exact hj)
  obtain rfl : e₂ = e' := hm.opened.2.2.1 _ h₂ _ he rfl
  exact ⟨e₂, h₂, hg.1, congrFun hg.2.2.2 j⟩
theorem follows_answer (A : Mat) (hm : m.Inv) {τ a ct k} (ha : m.tokens τ = some a) (hc : a.bound = some ct)
    (hk : m.keys a.key = some k) (w c b) {X P Q} (h : Copies g m X P Q) :
    Follows g (reset P Q) ((guard (based A True)).answer m τ k a ct w c b) ((guard (copying A)).answer m τ k a ct w c b) := by
  obtain ⟨hi, ho⟩ := listed_opened hm ha hc hk
  refine .bind (follows_masks ..) fun v => .bind (follows_turnsOf _) fun r => .known
    (v := fun j => if j ∈ k.D \ G.C then cell g k.grp j k.i (k.ds j) else 0) (fun s => each_known s fun j => ?_) (.get fun s => ?_)
  · split_ifs with hj
    · rw [fixed_hidden (mem_sdiff.1 hj).2, cell, min_comm, max_comm]
    · rfl
  · have e : ∑ j ∈ k.D \ G.C, rot (r j) (if j ∈ k.D \ G.C then cell g k.grp j k.i (k.ds j) else 0) =
        ∑ j ∈ k.D \ G.C, rot (r j) ((Q k.kid j).1 k.i + line G.C k.i • modq (Q k.kid j).2.1) :=
      sum_congr rfl fun j hj => by
        obtain ⟨e, he, h1, h2⟩ := ho j hj
        rw [if_pos hj, h.2 _ he k.i hi, h1, h2]
    simp only [e]
    exact .pure _

/-! ## Open and Offer -/
theorem hook_open (A : Mat) {o e a sum kid} (ha : m.offers o = some a) (ok : OpenOk m a e) {Pre : Mid G → Mid G → Prop}
    (pre : ∀ s t, Pre s t → Rel g m s t) : Hook g g I (Rel g) Twice Pre ((guard (based A True)).open m o (newKey e a sum kid))
      ((guard (copying A)).open m o (newKey e a sum kid)) m fun _ => m.afterOpen o (newKey e a sum kid) := by
  refine ALe.test_bind _ (fun hg s t hst F F' _ hF => ?_) fun _ s t h => pre s t h
  obtain ⟨P, Q, rfl, hc⟩ := pre s t hst
  refine (mean_pure (some (s.seed o), s) F).trans_le (le_trans (hF _ _ _ ?_) (mean_pure
    (some (s.seed o), reset P (update Q kid (update (Q kid) a.i (P o, s.x o))) s) F').ge)
  refine ⟨_, _, rfl, fun o' a' h' => hc.1 o' a' ?_, fun x hx j hj => ?_⟩
  · by_cases eo : o' = o
    · subst eo; simp [Mem.afterOpen] at h'
    · simpa [Mem.afterOpen, update_of_ne eo] using h'
  · rcases List.mem_cons.1 hx with rfl | hx
    · simpa [newKey, ← ok.1, ← ok.2.2.2.1] using hc.1 o a ha j hj
    · rw [← hc.2 x hx j hj]
      by_cases ek : x.2.1 = kid
      · rw [ek, update_self, update_of_ne (show x.1 ≠ a.i from (hg x hx ek).2)]
      · rw [update_of_ne ek]
/-- The streams of an offer with the digest d. -/
def streamsAt (g : Oracle G) (m : Mem G) (grp : Bytes) (i : Party G) (d : Dig) (j : Party G) : Share :=
  if j ∈ G.C then (g (.inr (.g (.pair (m.named i j) (.deal grp i j d)))) : Share) else cell g grp i j d
theorem fixed_stream (grp i j d) (s : Mid G) : Common.fixed g ((byPair m i j (.deal grp i j d) : MidAct G Share).run s) =
    .pure (some (streamsAt g m grp i d j), s) := by
  unfold streamsAt
  split_ifs with hj
  · simp only [byPair, if_pos hj, up_run, fx_map]; exact PMF.pure_map _ _
  · exact fixed_hidden hj ..
def cellOf (g : Oracle G) (st : Label G) (sd : Seed) : Dig × Cover := g (.inr (.g (.commit st sd)))
def shutTo (m : Mem G) (st : Label G) (x : Pair) (sd : Seed) (d : Dig) (K : Mid G) : Mid G := { K with
  log := (.inl (.commit st sd), d) :: K.log, fresh := d :: K.fresh, seed := update K.seed m.next sd, x := update K.x m.next x }
theorem mean_draw (l : PMF β) (f : β → MidAct G α) (s : Mid G) (F) :
    mean (Common.fixed g ((up (sample l) >>= f).run s)) F = mean l fun x => mean (Common.fixed g ((f x).run s)) F := by
  simp only [act_run_bind, up_run, fx_bind, fx_map, fx_sample, mean_bind, mean_map]
theorem mean_shut (st x v) (f : Dig × Cover → MidAct G α) (s : Mid G) (F) :
    mean (Common.fixed g ((shut m st x v >>= f).run s)) F = mean (unif Seed) fun sd => mean (Common.fixed g
      ((f ((cellOf g st sd).1, v + (cellOf g st sd).2)).run (shutTo m st x sd (cellOf g st sd).1 s))) F := by
  rw [shut, LawfulMonad.bind_assoc, mean_draw]; rfl
theorem mean_known {q : MidAct G β} {v : β} (f : β → MidAct G α) (s : Mid G) (F)
    (h : Common.fixed g (q.run s) = .pure (some v, s)) :
    mean (Common.fixed g ((q >>= f).run s)) F = mean (Common.fixed g ((f v).run s)) F := by
  rw [act_run_bind, fx_bind, h, PMF.pure_bind]
theorem mean_get (f : Mid G → MidAct G α) (s : Mid G) : (get >>= f).run s = (f s).run s := rfl
theorem mean_end (e : Mid G → Mid G) (a : α) (s : Mid G) (F) :
    mean (Common.fixed g ((modify e >>= fun _ => pure a : MidAct G α).run s)) F = F (some a, e s) := mean_pure _ _
theorem mean_ret (a : α) (s : Mid G) (F) : mean (Common.fixed g ((pure a : MidAct G α).run s)) F = F (some a, s) :=
  mean_pure _ _
theorem based_offer (A : Mat) (grp i) : (guard (based A True)).offer m grp i = (up (sample G.piece) >>= fun x =>
    shut m (.piece grp i) x (ofPlain (image A x)) >>= fun sent => each G.N (fun j => byPair m i j (.deal grp i j sent.1)) >>=
      fun u => pure (sent, padded G.T i (modq x.1) u)) := rfl
theorem copying_offer (A : Mat) (grp i) : (guard (copying A)).offer m grp i = (up (sample G.piece) >>= fun x => get >>= fun K =>
    shut m (.piece grp i) x (ofPlain (image A x)) >>= fun sent => each G.N (fun j =>
      if j ∈ G.C ∨ sent.1 ∉ K.fresh then byPair m i j (.deal grp i j sent.1) else up (sample (unif Share))) >>= fun u =>
      modify (fun K => { K with points := update K.points m.next fun j => u j - line G.C j • modq x.1 }) >>= fun _ =>
      pure (sent, padded G.T i (modq x.1) u)) := rfl
theorem copies_offer {X P Q} (hc : Copies g m X P Q) (grp i x d v) : Copies g (m.afterOffer grp i (d, v)) (update X m.next x)
    (update P m.next fun j => streamsAt g m grp i d j - line G.C j • modq x.1) Q := by
  refine ⟨fun o a ha j hj => ?_, hc.2⟩
  by_cases eo : o = m.next
  · subst eo
    obtain rfl : _ = a := by simpa [Mem.afterOffer] using ha
    simp only [update_self, streamsAt, if_neg hj, sub_add_cancel]
  · simp only [update_of_ne eo]
    exact hc.1 o a (by simpa [Mem.afterOffer, update_of_ne eo] using ha) j hj
theorem hook_offer (A : Mat) (grp i) : Hook g g I (Rel g) Twice (Rel g m) ((guard (based A True)).offer m grp i)
    ((guard (copying A)).offer m grp i) m fun out => m.afterOffer grp i out.1 := by
  rintro s _ ⟨P, Q, rfl, hc⟩ F F' hB hF
  rw [based_offer, copying_offer, mean_draw, mean_draw]
  refine mean_mono _ fun x _ => ?_
  rw [mean_get, mean_shut, mean_shut]
  refine mean_mono _ fun sd _ => ?_
  generalize cellOf g (.piece grp i) sd = o
  rw [mean_known _ _ _ (each_known _ fun j => fixed_stream grp i j o.1 _), mean_ret]
  by_cases hd : o.1 ∈ s.fresh
  · exact (hB _ _ (.inl fun n => (List.nodup_cons.1 n).1 hd)).trans_le zero_le
  rw [mean_known (v := streamsAt g m grp i o.1) _ _ _ (each_known _ fun j => by
    rw [if_pos (Or.inr (show o.1 ∉ (reset P Q s).fresh from hd))]; exact fixed_stream grp i j o.1 _), mean_end]
  exact hF _ _ _ ⟨_, Q, rfl, copies_offer hc ..⟩

theorem hooks (A rho) (hm : m.Inv) : Hooks g g (guard (based A True)) (guard (copying A)) rho A (fun _ _ _ => True)
    (fun _ _ _ => True) I (Rel g) Twice m :=
  have w (K0) := (parts_based m K0 A).guard (graded_holds _ _)
  have same {α} {m0 : Mem G} {e : α → Mem G} (h0 : m0.offers = m.offers ∧ m0.opened = m.opened)
      (h : ∀ a, (e a).offers = m.offers ∧ (e a).opened = m.opened) (r : Option α) :
      (r.elim m0 e).offers = m.offers ∧ (r.elim m0 e).opened = m.opened := by cases r; exacts [h0, h _]
  { h := by rintro x s _ ⟨P, Q, rfl, -⟩; rfl
    f := by rintro x s _ ⟨P, Q, rfl, -⟩; rfl
    note := by rintro y d s _ ⟨P, Q, rfl, h⟩; exact ⟨P, Q, rfl, h⟩
    name := fun _ _ _ _ h => h
    vouch := fun _ _ _ _ _ _ _ _ _ h => h
    taken := fun _ _ _ _ _ _ _ _ _ h => h
    offer := fun grp i _ => hook_offer A grp i
    «open» := fun _ _ _ _ _ ha ok => hook_open A ha ok fun _ _ h => h.1
    agree := fun _ k j _ _ => hook_same hm (fun _ _ _ _ => follows_give A ..) (fun K => (w K).give k j _)
      (same ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩) fun _ _ h => h
    check := fun _ k _ tag _ _ _ => hook_same hm (fun _ _ _ _ => follows_checks A ..)
      (fun K => .each fun j => .ite _ (fun _ => (w K).take k j _ (tag j)) fun _ => .pure _)
      (same ⟨rfl, rfl⟩ fun _ => by split_ifs <;> exact ⟨rfl, rfl⟩) fun _ _ h => h
    keep := fun κ k _ sum _ _ _ _ => hook_same hm (fun _ _ _ _ => follows_keep A ..) (fun K => (w K).keep κ k _ _ sum)
      (same ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩) fun _ _ h => h.1
    commit := fun _ k _ => hook_same hm (fun _ _ _ _ => follows_commit A k) (fun K => (w K).commit k)
      (same ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩) fun _ _ h => h
    reveal := fun _ τ k _ a _ _ _ _ _ _ _ _ _ _ => hook_same hm (fun _ _ _ _ => follows_reveal A ..)
      (fun K => (w K).reveal τ k a _) (same ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩) fun _ _ h => h.1
    answer := fun τ _ a ct k _ _ _ _ b ha hc hk => hook_same hm (fun _ _ _ h => follows_answer A hm ha hc hk _ _ b h)
      (fun K => (w K).answer τ k a ct _ _ b) (same ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩) fun _ _ h => h.1
    enter := fun _ _ r _ sum v _ _ _ _ => hook_same hm (fun _ _ _ _ => follows_enter A ..)
      (fun K => (w K).enter _ _ r _ sum v) (same ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩) fun _ _ h => h.1
    give := fun _ k j _ _ _ _ _ => hook_same hm (fun _ _ _ _ => follows_give A ..) (fun K => (w K).give k j _)
      (same ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩) fun _ _ h => h
    take := fun _ k nu J γ tag _ _ => hook_same hm (fun _ _ _ _ => follows_takes A ..)
      (fun K => .each fun j => .ite _ (fun _ => (w K).take k j _ (tag j)) fun _ => .pure _)
      (same ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩) fun _ _ h => h }

theorem copies (hK : Keeping) (E : Event G) (𝒜 : Attacker G) (hC : #G.C < G.T) (hP : 0 < G.P) :
    safe (based · True) E 𝒜 ≤ safe copying E 𝒜 := by
  obtain ⟨I, hI⟩ := hK G hC hP
  refine game_le 𝒜 fun g A rho => worth_rel (I := I) sees_true (fun m hm => hooks A rho (hI.inv m hm))
    (fun x s => hI.keep g _ rho A x s) (fun x s b r hr n => b ?_) (fun m y d s b => b) (fun f ok x m s b h => b h.1.2.1)
    ?_ _ _ _ ⟨rfl, hI.start, 0, 0, rfl, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · exact n.sublist (fx_leaves g (step_walks (parts_based s.1 s.2 A) rho A x s.2 (.refl ..)).leaves r hr).1.sublist
  · rintro f ok x m s _ _ ⟨P, Q, rfl, -⟩ h; exact h
end Flurry.Deal
