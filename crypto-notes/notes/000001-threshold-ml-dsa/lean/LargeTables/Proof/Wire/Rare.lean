import LargeTables.Proof.Wire.Rare.Probes

/-! # The chance that a test in the log holds -/
noncomputable section
namespace LargeTables.Wire
namespace Rare
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinCores.Wire.Locks (Reads lazy_or)
open MoulinTables.Wire.Locks (reads_off reads_each keeps_drawn test_stays)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Rec R} {M : Mem R} {S : Side R} {K : Cells R}

variable (C C') in
def Shut (B : Rec R) (S : Side R) (K : Cells R) : Prop := Kept C B S.opened ∧ ∀ c, K c ≠ none → Ok C' B S.opened K c
variable (C C') in
/-- The end of a step: the log is as before, or it has one more test, which is rare. -/
def Ends (b : Bool) (S : Side R) (B' : Rec R) (S' : Side R) (K' : Cells R) : Prop := Shut C C' B' S' K' ∧
  (S'.log = S.log ∨ b = true ∧ ∃ q, S'.log = q :: S.log ∧ lazy Cell.law (q.check C C') K' True ≤ .ofReal p.luck)
theorem Shut.step (h : Shut C C' B S K) {B' S' K'} (k : Kept C B' S'.opened) (o : B.opened ⊆ B'.opened) (j : ∀ l y, B.jobs l = some y → B'.jobs l = some y)
    (u : S.opened ⊆ S'.opened) (g : Grows K K') (n : ∀ c, ¬ Ok C' B' S'.opened K' c → K' c = K c) : Shut C C' B' S' K' :=
  ⟨k, fun c hc => by_contra fun x => x ((h.2 c (n c x ▸ hc)).mono o j u g)⟩
/-- Reads of cells that may be drawn keep the invariant. -/
theorem Shut.reads (h : Shut C C' B S K) {α : Type} {q : OnCells R α} {A : Cell R → Prop} (rd : Reads A q) {r} (hr : r ∈ (lawWith (ro Cell.law) q K).support)
    (a : ∀ c, A c → Ok C' B S.opened r.2 c) : Shut C C' B S r.2 :=
  h.step h.1 le_rfl (fun _ _ => id) le_rfl (fun _ _ => keeps_drawn hr) fun c hc => reads_off rd hr fun x => hc (a c x)
theorem Shut.key (h : Shut C C' B S K) {c : KeyAt p} (n : c ∉ S.opened) : K (.table (.key c.use c.view c.pos c.owner)) = none :=
  by_contra fun x => n (h.2 _ x)
theorem reads_allTrue {U : Set (KeyAt p)} (l : List (KeyAt p × R.K)) (h : ∀ g ∈ l, g.1 ∈ U) : Reads (Bare U) (allTrue l) := by
  induction l with
  | nil => trivial
  | cons g l ih =>
    exact Reads.bind (p := keyCell g.1) ⟨h g List.mem_cons_self, fun _ => trivial⟩ fun _ => (ih fun x hx => h x (List.mem_cons_of_mem _ hx)).bind fun _ => trivial

theorem hash_step (h : Shut C C' B S K) (z : Hash R) {r} (hr : r ∈ (lawWith (ro Cell.law) (second C C' (.hash z) S) K).support) :
    Ends C C' true S B r.1.2 r.2 := by
  have rd : Reads (Bare S.opened) (cell (.table (.hash z))) := ⟨trivial, fun _ => trivial⟩
  have plain {r} (hr : r ∈ (lawWith (ro Cell.law) ((·, S) <$> cell (.table (.hash z))) K).support) : Ends C C' true S B r.1.2 r.2 := by
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨h.reads rd hx fun _ => Bare.ok, .inl rfl⟩
  simp only [second] at hr
  split_ifs at hr
  swap
  · exact plain hr
  split at hr
  · rename_i g e
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    have sh := h.reads rd hx fun _ => Bare.ok
    exact ⟨sh, .inr ⟨rfl, _, rfl, key_le _ _ (sh.key (by simpa using List.find?_some e))⟩⟩
  · rename_i e
    obtain ⟨t, ht, hr⟩ := mem_lawWith_seq.1 hr
    have sh := h.reads (reads_allTrue (U := S.opened) _ fun g hg => by simpa using List.find?_eq_none.1 e g hg) ht fun _ => Bare.ok
    split_ifs at hr <;> obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    · exact ⟨sh.reads (A := Bare S.opened) (q := cell (.spot (spotOf z))) ⟨trivial, fun _ => trivial⟩ hx fun _ => Bare.ok, .inl rfl⟩
    · exact ⟨sh.reads rd hx fun _ => Bare.ok, .inl rfl⟩
/-- A probe that is sound reads cells that may be drawn, and one that is not is rare. -/
theorem probe_step (h : Shut C C' B S K) {ok : Prop} {q : Probe R}
    (a : ok → ∀ r ∈ (lawWith (ro Cell.law) (q.check C C') K).support, Shut C C' B S r.2) (b : ¬ ok → lazy Cell.law (q.check C C') K True ≤ .ofReal p.luck)
    {r} (hr : r ∈ (runs C C' (op (.probe ok q)) S K).support) : Ends C C' true S B r.1.2 r.2 := by
  rw [runs, op, serve_call] at hr
  simp only [second] at hr
  split_ifs at hr with x
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨a x y hy, .inl rfl⟩
  · cases mem_lawWith_pure.1 hr
    exact ⟨h, .inr ⟨rfl, q, rfl, b x⟩⟩
theorem test_step (F : Fine (R := R) C C') (h : Shut C C' B S K) {j v π} (a : B.Allows C (.test j v π)) {r}
    (hr : r ∈ (runs C C' (probed C C' True j v π B M) S K).support) : Ends C C' true S B r.1.2 r.2 := by
  unfold probed at hr
  rcases e : B.jobs (.number (numbered v)) with _ | ⟨J, chals⟩ <;> rw [e] at hr
  · cases mem_lawWith_pure.1 hr; exact ⟨h, .inl rfl⟩
  dsimp only [Option.elim] at hr
  split_ifs at hr with o
  · obtain ⟨x, hx, hr⟩ := mem_runs_seq hr
    obtain ⟨x, hx', rfl⟩ := mem_runs_map (q := coversO v) hx
    obtain ⟨y, hy, rfl⟩ := mem_runs_map hr
    suffices Ends C C' true S B y.1.2 y.2 from this
    obtain ⟨s, m, -⟩ := (still_covers (U := S.opened)).post hx'
    have sh := h.reads (still_covers (U := S.opened)).reads m fun _ => Bare.ok
    rw [covers_via] at m
    have held := held_of_run m
    dsimp only at hy sh held ⊢
    rw [s] at hy
    refine probe_step sh (fun ok r hr => ?_) (fun no => ?_) hy
    · rw [keeper_run held] at hr
      refine sh.reads (reads_holds (A := Ok C' B S.opened r.2) fun l hl => ?_) hr fun _ => id
      exact ⟨o, J, chals, x.1.1, e, held.keep fun _ _ => keeps_drawn hr, ok l hl⟩
    · rw [lazy_mean, keeper_run held]
      simp only [Agrees, not_forall] at no
      obtain ⟨l, hl, ne⟩ := no
      refine holds_le hl (by_contra fun d => ne ?_)
      obtain ⟨-, J', chals', z, e', held', t⟩ := sh.2 _ d
      cases e.symm.trans e'
      rw [t, Held.unique (v := v) held held']; rfl
  · rw [pure_bind] at hr
    obtain ⟨y, hy, rfl⟩ := mem_runs_map hr
    have c : 0 < #((v.list.signers \ C).erase j) := by
      have h₁ : #v.list.signers = p.T := h.1.number j (numbered v) a.1
      have h₂ := le_card_sdiff C v.list.signers
      have h₃ := pred_card_le_card_erase (s := v.list.signers \ C) (a := j)
      have h₄ := (card_le_card F.sub).trans_eq F.card
      have := F.two
      omega
    obtain ⟨l, hl⟩ := card_pos.1 c
    suffices Ends C C' true S B y.1.2 y.2 from this
    exact probe_step h False.elim (fun _ => keeper_shut hl fun y => by_contra fun d => o (h.2 _ d).1) hy

theorem step (F : Fine (R := R) C C') (h : Shut C C' B S K) (x : Post R) {r} (hr : r ∈ (runs C C' (lockO C C' x (B, M)) S K).support) :
    Ends C C' (counted x) S r.1.1.2.1 r.1.2 r.2 := by
  unfold lockO board at hr
  split_ifs at hr with a
  swap
  · cases mem_lawWith_pure.1 hr; exact ⟨h, .inl rfl⟩
  cases x with
  | hash z =>
    obtain ⟨y, hy, rfl⟩ := mem_runs_map hr
    rcases e : M.set z with _ | w <;> rw [e] at hy
    · rw [Option.elim_none, runs, op, serve_call] at hy; exact hash_step h z hy
    · cases mem_lawWith_pure.1 hy; exact ⟨h, .inl rfl⟩
  | send j l J chals =>
    obtain ⟨y, hy, hr⟩ := mem_runs_seq hr
    obtain ⟨s, n⟩ := calm_send (U := S.opened) l M S K y hy
    obtain ⟨w, hw, hr⟩ := mem_runs_seq hr
    rw [runs, op, serve_call, s] at hw
    cases mem_lawWith_pure.1 hw; cases mem_lawWith_pure.1 hr
    refine ⟨h.step (h.1.sent a) (fun v hv => ?_) (fun l' y e => ?_) Set.subset_union_left (fun _ _ => keeps_drawn hy) n, .inl rfl⟩
    · cases l <;> first | exact hv | exact .inl hv
    · have : (B.sent C j l J chals).jobs = update B.jobs l (some (J, chals)) := by cases l <;> rfl
      show (B.sent C j l J chals).jobs l' = _
      rw [this]
      by_cases c : l' = l
      · subst c; rw [update_self, ← e, a.2.2.1.resolve_left (by rw [e]; nofun)]
      · rw [update_of_ne c, e]
  | test j v π =>
    obtain ⟨y, hy, rfl⟩ := mem_runs_map hr
    obtain ⟨sh, lg⟩ := test_step F h a hy
    exact ⟨⟨sh.1.cleared _, sh.2⟩, lg⟩
  | «show» j v i k =>
    obtain ⟨y, hy, rfl⟩ := mem_runs_map hr
    suffices Ends C C' true S B y.1.2 y.2 from this
    refine probe_step h (fun ok r hr => h.reads (A := Bare S.opened) ?_ hr fun _ => Bare.ok) (fun no => ?_) hy
    · exact Reads.map _ ⟨h.1.shown a.1 a.2 ok, fun _ => trivial⟩
    · exact key_le _ _ (h.key fun m => no (h.1.locks _ _ _ m))
end Rare
open Rare Common Common.KeyOnly Classical

theorem rare : Rare := fun p R C C' D n F _ calls => by
  let full (x : Post R) (u : (Rec R × Mem R) × Side R) : OnCells R (x.Reply × (Rec R × Mem R) × Side R) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> (lockO C C' x u.1).serve (second C C') u.2
  have e₀ : lose₂ C C' (beside' (lockO C C') D) =
      mean (lawWith (under (ro Cell.law) full) D ((({}, {}), {}), fun _ => none)) fun r => risk C C' r.2.1.2 r.2.2 := by
    unfold lose₂ under' beside'
    rw [serve_map, serve_serve_pair, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve]
  have key (x : Post R) (t : ((Rec R × Mem R) × Side R) × Cells R) (h : Shut C C' t.1.1.1 t.1.2 t.2) :
      ∀ r ∈ (lawWith (ro Cell.law) (full x t.1) t.2).support, Ends C C' (counted x) t.1.2 r.1.2.1.1 r.1.2.2 r.2 := fun r hr => by
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    exact step F h x hy
  rw [e₀]
  have := mean_lawWith_le_calls (h := under (ro Cell.law) full) (Ψ := fun t => risk C C' t.1.2 t.2) (δ := .ofReal p.luck)
    (Inv := fun _ t => Shut C C' t.1.1.1 t.1.2 t.2) (c := fun _ => false) (fun x t _ _ i r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact (key x t i y hy).1) (fun x t _ _ i => by
      rw [under, mean_map, show risk C C' t.1.2 t.2 = _ from (MoulinTables.Wire.Locks.test_stays (full x t.1) (anyTrue C C' t.1.2.log) t.2).symm,
        ← mean_add_const]
      refine mean_mono _ fun r hr => ?_
      rcases (key x t i r hr).2 with l | ⟨c, q, l, le⟩
      · simp only [risk, l]; exact le_self_add
      · simp only [risk, l, c, Bool.toNat_true, Nat.cast_one, one_mul]
        exact (MoulinCores.Wire.Locks.lazy_or _ _ _).trans ((add_le_add le le_rfl).trans_eq (add_comm _ _)))
    calls (Prog.Calls.none D 0).law (s := ((({}, {}), {}), fun _ => none)) ⟨Kept.start, fun _ h => absurd rfl h⟩
  refine this.trans_eq ?_
  rw [show risk C C' ({} : Side R) (fun _ => none) = 0 by simp [risk, anyTrue, MoulinCores.Wire.Locks.lazy_pure], zero_add]

end LargeTables.Wire
