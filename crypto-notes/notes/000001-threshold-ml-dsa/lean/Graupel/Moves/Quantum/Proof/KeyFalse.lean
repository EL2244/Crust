import Graupel.Moves.Quantum.Proof.KeyFalseLicense
/-! # World false of each host agrees with the world free until the comparison stops -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (i w : ℕ) {N : Naming L kem} {α : Type} {κ : Pairs L kem}

/-- Two points with one distribution of the value. -/
abbrev Pairing (L : Line) (kem : Kem) := {c : Duo L kem // (Cell.law c.2.1.1).map c.2.1.2 = (Cell.law c.2.2.1).map c.2.2.2}
abbrev Pairing.Ans (c : Pairing L kem) : Type := c.1.1.Ans
def Fair (pt : Points N) : Prop := ∀ s ρ, (Cell.law (pt s ρ).1).map (pt s ρ).2 = ρ.2.2.dist
theorem fair_open : Fair (N := N) open' := fun _ _ => PMF.map_id _
theorem fair_ranked : Fair (N := N) ranked := fun _ _ => PMF.map_id _
theorem Fair.point {pub : Points N} (a : Fair pub) (w) : Fair (point w pub) := fun s ρ => by
  unfold Named.point
  cases within w ρ.1; exacts [a s ρ, spot_law s.v.Inner ρ.2.1 ρ.2.2 (some _)]
theorem fair_looked (b) : Fair (N := N) (looked i w b) := fun s ρ => by
  unfold looked
  by_cases o : ¬ b ∧ ¬ s.Stop i ∧ s.Hit ρ.2.1 ρ.2.2 ∧ within i ρ.1 = none
  exacts [by rw [if_pos o]; exact fair_ranked s ρ, by rw [if_neg o]; exact fair_open.point w s ρ]
/-- A read as a call at its pair of points, and both worlds as one host on such calls. -/
def both {pt : Points N} (a : Fair pt) (s : State N) (c : Sight N) : Prog (Pairing L kem) Pairing.Ans c.Ans := (written i s.f s.v.Inner c).elim
  (call (R := Pairing.Ans) ⟨⟨c.2.2.2, pt s c.2, point i ranked s c.2⟩, (a ..).trans (fair_ranked.point i ..).symm⟩) pure
def paired : (c : Visit L kem) → State N → Prog (Pairing L kem) Pairing.Ans (c.Ans × State N)
  | .send (.inl _), s => pure (s.v.keys, s)
  | .send (.inr x), s => (code F i x s).via (both i (fair_open.point w) s)
  | .ask p, s | .look p, s => (·, s) <$> both i (fair_looked i w false) s (s.γ, s.v.shown p.1 p.2, p)
abbrev left (c : Pairing L kem) : Pt (Cell.Ans (L := L) (kem := kem)) c.Ans := c.1.2.1
abbrev right (c : Pairing L kem) : Pt (Cell.Ans (L := L) (kem := kem)) c.Ans := c.1.2.2
theorem both_via {pt : Points N} (a : Fair pt) (s c) : (both i a s c).via (fun c => (left c).read) = reader i pt s c ∧
    (both i a s c).via (fun c => (right c).read) = reader i (point i ranked) s c := by
  unfold both reader
  cases written i s.f s.v.Inner c; exacts [⟨via_call .., via_call ..⟩, ⟨rfl, rfl⟩]
theorem paired_via : (fun c s => (paired (N := N) F i w c s).via fun c => (left c).read) = hosted F i w false ∧
    (fun c s => (paired (N := N) F i w c s).via fun c => (right c).read) = free F i := by
  constructor <;> funext c s <;> rcases c with (_ | x) | p | p <;> simp only [paired, Common.via_map, via_via, both_via] <;>
    first | rfl | exact congrArg _ (both_via ..).1 | exact congrArg _ (both_via ..).2
theorem noDraw_both {pt : Points N} (a : Fair pt) (s c) : NoDraw (both i a s c) := by
  unfold both; cases written i s.f s.v.Inner c; exacts [noDraw_call _, trivial]
theorem noDraw_paired (c) (s : State N) : NoDraw (paired F i w c s) := by
  rcases c with (_ | x) | p | p
  exacts [trivial, noDraw_via (noDraw_code ..) (noDraw_both i _ s), noDraw_map _ (noDraw_both ..), noDraw_map _ (noDraw_both ..)]
variable {i w}
theorem asked_both {pt : Points N} {a : Fair pt} {s c g z} (m : z ∈ asked g (both i a s c)) : z.1 = ⟨c.2.2.2, pt s c.2, point i ranked s c.2⟩ := by
  unfold both at m
  cases e : written i s.f s.v.Inner c <;> rw [e] at m
  · cases List.mem_singleton.1 m; rfl
  · cases m

/-! ## Runs that have stopped -/
variable {F} {s s' : State N} {x : Door L kem} {G G' : (c : Sight N) → c.Ans}
theorem pass_lost : (pass F i G x s).2.Lost ↔ s.Lost ∨ s.Fresh i x ∧ (¬ s.ρ.Lets x ∨ s.Misfit F i x ∨ ∃ η, s.Exposes F i x η) := by
  simp only [State.Lost, pass, State.after, exists_or, exists_and_left]; tauto
theorem early_pass : early F s.v s.l x <:+ (pass F i G x s).2.l := pass_l F i G x s ▸ early_suffix ..
theorem suffix_pass : s.l <:+ (pass F i G x s).2.l := ((List.suffix_append ..).trans (suffix_early F ..)).trans early_pass
theorem Split.symm (a : Split i s s') : Split i s' s := ⟨a.1.symm, a.2.imp a.1.1 fun ⟨t, p, q, z⟩ => ⟨t, q, p, z⟩⟩
theorem Split.step (g c) (a : Split i s s') : Split i (eval g (paired F i w c s)).2 s' := by
  rcases c with (_ | x) | p | p
  case send.inr =>
    rw [paired, eval_via, eval_code]
    rcases a.2 with o | ⟨t, p, q, z⟩
    · exact ⟨iff_of_true (pass_lost.2 (.inl o)) (a.1.1 o), .inl (pass_lost.2 (.inl o))⟩
    · exact ⟨(pass_lost.trans (or_iff_left fun u => u.1.2 (z.mono (p.trans (List.suffix_append ..))))).trans a.1, .inr ⟨t, p.trans suffix_pass, q, z⟩⟩
  all_goals simpa only [paired, eval_map, eval_pure] using a
/-- The results are equal, or both runs have stopped in one way. -/
def Akin (i : ℕ) (r r' : α × State N) : Prop := r = r' ∨ Split i r.2 r'.2
theorem Split.ends (a : Split i s s') {p p' : Guest L kem α} {r r'} (e : Ends (p.serve (paired F i w) s) r)
    (e' : Ends (p'.serve (paired F i w) s') r') : Akin i r r' :=
  .inr (ends_serve (Split i · r.2) (noDraw_paired F i w) (fun g c _ => .step g c) e'
    (ends_serve (Split i · s') (noDraw_paired F i w) (fun g c _ => .step g c) e a).symm).symm
/-- If all results of a part of a call have stopped in one way, then the run is settled. -/
theorem settled {q : Prog (Sight N) Sight.Ans (x.Reply × State N)} (n : NoDraw q) (k : x.Reply → Guest L kem α) (t)
    (h : ∀ G G', Split i (eval G q).2 (eval G' q).2) :
    Det left right (Akin i) (q.via (both i (fair_open.point w) s) >>= fun r => (k r.1).serve (paired F i w) r.2) t :=
  det_settled fun _ _ e e' => by
    obtain ⟨g, e⟩ := ends_bind (noDraw_via n (noDraw_both i _ s)) e
    obtain ⟨g', e'⟩ := ends_bind (noDraw_via n (noDraw_both i _ s)) e'
    rw [eval_via] at e e'
    exact (h _ _).ends e e'

/-! ## The run -/
theorem det_run (a : Level i w) (stays : ∀ x v γ c η e, γ.tied η = some e → (N.plant x v γ c).tied η = some e) (p : Guest L kem α) (s : State N) (t)
    (h : s.Stop i ∨ Good i s κ ∧ ∀ c, t c ≠ none → Licensed i w s s.l s.v.Inner c.1) :
    Det left right (Akin i) (p.serve (paired F i w) s) t := by
  induction p generalizing s t with
  | ret b => exact .inl rfl
  | draw q k ih => exact fun b _ => ih b s t h
  | ask c k ih =>
  by_cases stop : s.Stop i
  · exact det_settled fun _ _ => Split.ends ⟨.rfl, stop.imp id fun z => ⟨_, List.suffix_refl _, List.suffix_refl _, z⟩⟩
  obtain ⟨g, old⟩ := h.resolve_left stop
  obtain ⟨Q, q⟩ := g.sane
  have n₀ : ¬ Spoilt i s.l := fun z => stop (.inr z)
  have apart {l} (n : ¬ Spoilt i l) (f : Fine l) (c c' : Pairing L kem) (p : Licensed i w s l s.v.Inner c.1) (p' : Licensed i w s l s.v.Inner c'.1)
      (m : (left c').1 = (left c).1 ∨ (right c').1 = (right c).1) : c' = c := Subtype.ext (p.apart a n f p' m)
  have look (p : Key × PrfIn kem.CT) (k : p.2.Ans → Guest L kem α) (ih : ∀ y (s : State N) t, (s.Stop i ∨ Good i s κ ∧ ∀ c : Pairing L kem, t c ≠ none →
      Licensed i w s s.l s.v.Inner c.1) → Det left right (Akin i) ((k y).serve (paired F i w) s) t) : Det left right (Akin i)
      (((·, s) <$> both i (fair_looked i w false) s (s.γ, s.v.shown p.1 p.2, p)) >>= fun r => (k r.1).serve (paired F i w) r.2) t := by
    have new : Licensed i w s s.l s.v.Inner ⟨p.2, looked i w false s (s.v.shown p.1 p.2, p), point i ranked s (s.v.shown p.1 p.2, p)⟩ := by
      unfold looked
      split
      · rename_i o
        exact .inr (.inr ⟨p.1, p.2, _, rank_lt o.2.2.1, by rw [point_eq, o.2.2.2]; rfl⟩)
      · rename_i o
        exact g.read a n₀ q.past (List.Subset.refl _) (fun _ _ _ c _ _ => .inl c) (.inr rfl) fun u v => o ⟨nofun, stop, v, u⟩
    rw [bind_map_left]
    refine det_bind (noDraw_both ..) _ (apart n₀ q.past) old fun g' _ => ⟨fun c m => asked_both m ▸ new, fun t' u _ => ih _ s t' (.inr ⟨g, fun c z => ?_⟩)⟩
    exact (u c z).elim (old c) fun m => asked_both m ▸ new
  rcases c with (_ | x) | p | p
  · exact ih _ s t h
  swap; · exact look p k ih
  swap; · exact look p k ih
  by_cases o : Spoilt i (early F s.v s.l x) ∨ ¬ s.ρ.Lets x ∨ s.Misfit F i x ∨ ∃ η, s.Exposes F i x η
  · refine settled (noDraw_code ..) k t fun G G' => ?_
    rw [eval_code, eval_code]
    refine ⟨pass_lost.trans pass_lost.symm, ?_⟩
    by_cases z : Spoilt i (early F s.v s.l x)
    · exact .inr ⟨_, early_pass, early_pass, z⟩
    · exact .inl (pass_lost.2 (.inr ⟨⟨fun u => stop (.inl u), fun u => z (u.mono (suffix_early ..))⟩, o.resolve_left z⟩))
  simp only [not_or, not_not, not_exists] at o
  obtain ⟨n₁, lets, fit, hid⟩ := o
  have fine (G : (c : Sight N) → c.Ans) : Fine (pass F i G x s).2.l := pass_l F i G x s ▸ sane_fine F _ q lets.1
  have f₁ : Fine (early F s.v s.l x) := fun e t j => fine (fun _ => Classical.arbitrary _) e t (j.trans early_pass)
  have sub : s.l ⊆ early F s.v s.l x := ((List.suffix_append ..).trans (suffix_early ..)).subset
  have first {ρ} (m : ρ ∈ raws F s.v x) : Licensed i w s (early F s.v s.l x) s.v.Inner ⟨ρ.2.2, point w open' s ρ, point i ranked s ρ⟩ :=
    g.read a n₁ f₁ sub (backed_early fit) (raws_cases F m) fun u ⟨η, z⟩ => hid η ⟨_, _, _, m, u, z⟩
  have old₁ (c) (z : t c ≠ none) : Licensed i w s (early F s.v s.l x) s.v.Inner c.1 :=
    (old c z).move a sub (backed_early fit) rfl (fun _ _ => id) fun _ _ _ _ => rfl
  obtain ⟨β, p, r, e, np, nr, ap, hr⟩ := code_split F i x s
  change Det _ _ _ ((code F i x s).via (both i (fair_open.point w) s) >>= fun r => (k r.1).serve (paired F i w) r.2) t
  rw [e, Common.via_bind, LawfulMonad.bind_assoc]
  refine det_bind (noDraw_via np (noDraw_both i _ s)) _ (apart n₁ f₁) old₁ fun g₁ _ => ?_
  have new₁ (c) (m : c ∈ asked g₁ (p.via (both i (fair_open.point w) s))) : Licensed i w s (early F s.v s.l x) s.v.Inner c.1 := by
    obtain ⟨z, j, m⟩ := asked_via _ _ _ c m
    exact asked_both m ▸ first (ap _ z j)
  refine ⟨new₁, fun t₁ u₁ _ => ?_⟩
  rw [eval_via]
  generalize (fun z => eval g₁ (both i (fair_open.point w) s z)) = G
  by_cases n₂ : Spoilt i (pass F i G x s).2.l
  · refine settled (nr _) k t₁ fun G₁ G₂ => ?_
    obtain ⟨_, e₁, l₁, -⟩ := hr G G₁; obtain ⟨_, e₂, l₂, -⟩ := hr G G₂
    rw [e₁, e₂]
    exact ⟨pass_lost.trans pass_lost.symm, .inr ⟨_, l₁ ▸ List.suffix_refl _, l₂ ▸ List.suffix_refl _, n₂⟩⟩
  have late := g.late lets fit n₂
  have old₂ (c) (z : t₁ c ≠ none) : Licensed i w s (pass F i G x s).2.l s.v.Inner c.1 :=
    ((u₁ c z).elim (old₁ c) (new₁ c)).move a early_pass.subset late rfl (fun _ _ => id) fun _ _ _ _ => rfl
  refine det_bind (noDraw_via (nr _) (noDraw_both i _ s)) _ (apart n₂ (fine G)) old₂ fun g₂ _ => ?_
  obtain ⟨G₀, e₀, l₀, coin⟩ := hr G fun z => eval g₂ (both i (fair_open.point w) s z)
  have new₂ (c) (m : c ∈ asked g₂ ((r (eval G p)).via (both i (fair_open.point w) s))) :
      Licensed i w s (pass F i G x s).2.l s.v.Inner c.1 ∧ ∀ rid b, x ≠ .join rid b := by
    obtain ⟨z, j, m'⟩ := asked_via _ _ _ c m
    obtain ⟨b, ek, _, _, handle, _, _, d, rfl, z', kept⟩ := coin z j
    have hb : s.v.Hidden (.hk b) := ⟨g.honest lets, g.honest lets⟩
    rw [asked_both m', z', seen, aim_shut (h := .hk b) rfl hb]
    exact ⟨g.read a n₂ (fine G) suffix_pass.subset ((backed_early fit).trans late) (.inl ⟨_, rfl, hb, _, kept, rfl, rfl, rfl⟩)
      (fun u => by rw [within_some, if_pos (show Steady.Shut i (.hk b) from a.one)] at u; cases u), nofun⟩
  refine ⟨fun c m => (new₂ c m).1, fun t₂ u₂ _ => ?_⟩
  rw [eval_via, e₀]
  refine ih _ _ t₂ (.inr ⟨g.pass stays lets fit (l₀ ▸ n₂), fun c z => ?_⟩)
  by_cases j : ∃ rid b, x = .join rid b
  · obtain ⟨rid, b, rfl⟩ := j
    exact g.carry stays a n₁ f₁ early_pass.subset (g.late lets fit (l₀ ▸ n₂)) (fun _ _ _ => rfl)
      ((u₂ c z).elim (fun z => (u₁ c z).elim (old₁ c) (new₁ c)) fun m => absurd rfl ((new₂ c m).2 _ _))
  · exact g.carry stays a n₂ (fine G) (l₀ ▸ List.Subset.refl _) (fun _ _ _ c _ _ => .inl (l₀ ▸ c)) (fun _ _ e => absurd ⟨_, _, e⟩ j)
      ((u₂ c z).elim (old₂ c) fun m => (new₂ c m).1)
/-- **World false of each host agrees with free until the comparison stops.** -/
theorem falses : Falses := fun E L kem F i N m n u b one three laws w near α p φ φ' top same split => by
  have det (κ e f) := det_run (F := F) (κ := κ) ⟨one, three, near⟩ laws.stays p (begin N m n u κ e f) (fun _ => none)
    (.inr ⟨⟨⟨_, .start κ _ m m n⟩, nofun, nofun, fun _ _ _ ⟨_, j, _⟩ => nomatch j⟩, fun _ z => absurd rfl z⟩)
  rw [← (paired_via F i w).1, ← (paired_via F i w).2]
  constructor <;> refine mean_mono _ fun κ _ => mean_mono _ fun e _ => mean_mono _ fun f _ => ?_ <;> rw [runs, runs, ← Common.via_serve, ← Common.via_serve]
  · refine (twins _ _ _ _ _ _ _ _ _ left right _ _ (·.2) (det κ e f) _ _ (fun _ => top _ _) ?_).trans_eq ((add_zero _).trans (one_mul _))
    rintro r r' (rfl | z); exacts [same _ _, split _ _ _ _ z]
  · refine (twins _ _ _ _ _ _ _ _ _ right left _ _ (·.2.symm) (det κ e f).swap _ _ (fun _ => top _ _) ?_).trans_eq ((add_zero _).trans (one_mul _))
    rintro r r' (rfl | z); exacts [same _ _, split _ _ _ _ z.symm]
end Graupel.Reshare.Moves.Named
