import Flurry.Proof.SettleRight
import Flurry.Proof.MaskEqual
import Common.Oracle
import Common.Basic
import Common.Prog
import Common.OracleGames.Proof.Relabel
import Common.MLDSA
import Common.Dist
import Common.Tools.Mean
/-! # dealing is at most the real world of Masks under asking, and Masking -/
noncomputable section
open Common
namespace Flurry.Settle
open Classical Finset Function
open scoped ENNReal
variable {G : Setting}

abbrev Both (G : Setting) := Two (Plain G) (Masks.Table G.N Spot Share)
/-- The masks of honest pairs go to the game's table, and all other points stay. -/
def route : (z : Bytes ⊕ Own G) → (z' : (Bytes ⊕ Own G) ⊕ Spot × Fin G.N × Fin G.N) × (Both G z' → Plain G z)
  | .inr (.hidden a b (.mask kid β lo hi)) =>
    if a = lo ∧ b = hi then ⟨.inr ((kid, β), lo, hi), id⟩ else ⟨.inl (.inr (.hidden a b (.mask kid β lo hi))), id⟩
  | z => ⟨.inl z, id⟩
def back' : (Bytes ⊕ Own G) ⊕ Spot × Fin G.N × Fin G.N → Bytes ⊕ Own G
  | .inl z => z | .inr (b, lo, hi) => .inr (.hidden lo hi (.mask b.1 b.2 lo hi))
theorem route_cases (z : Bytes ⊕ Own G) : route z = ⟨.inl z, id⟩ ∨ ∃ kid β lo hi,
    ∃ e : z = .inr (.hidden lo hi (.mask kid β lo hi)), route z = e ▸ ⟨.inr ((kid, β), lo, hi), id⟩ := by
  rcases z with y | (x | ⟨st, d⟩ | ⟨a, b, (_ | _ | ⟨kid, β, lo, hi⟩ | _)⟩) <;> try exact .inl rfl
  by_cases h : a = lo ∧ b = hi
  · obtain ⟨rfl, rfl⟩ := h; exact .inr ⟨kid, β, a, b, rfl, if_pos ⟨rfl, rfl⟩⟩
  · exact .inl (if_neg h)
theorem route_inj : Injective fun z : Bytes ⊕ Own G => (route z).1 := by
  refine LeftInverse.injective (g := back') fun z => ?_
  rcases route_cases z with h | ⟨kid, β, lo, hi, rfl, h⟩ <;> simp only [h] <;> rfl
theorem route_law (z : Bytes ⊕ Own G) :
    (laws plainLaw (fun _ => unif Share) (route z).1 : PMF (Both G _)).map (route z).2 = plainLaw z := by
  rcases route_cases z with h | ⟨kid, β, lo, hi, rfl, h⟩ <;> rw [h] <;> exact PMF.map_id _
variable (g : (z : (Bytes ⊕ Own G) ⊕ Spot × Fin G.N × Fin G.N) → Both G z)
def routed : (z : Bytes ⊕ Own G) → Plain G z := fun z => (route z).2 (g (route z).1)
def sided : (z : Bytes ⊕ Own G) → Plain G z := fun z => g (.inl z)
theorem agree : Agree (routed g) (sided g) := fun z hz => by
  rcases route_cases z with h | ⟨kid, β, lo, hi, rfl, -⟩
  · rw [routed, h]; rfl
  · exact (hz _ _ _ _ _ _ rfl).elim
theorem routed_mask (kid β) (lo hi : Fin G.N) :
    routed g (.inr (.hidden lo hi (.mask kid β lo hi))) = g (.inr ((kid, β), lo, hi)) := by
  rw [routed, show route (.inr (.hidden lo hi (.mask kid β lo hi))) = _ from if_pos ⟨rfl, rfl⟩]; rfl
theorem fixed_renamed {α : Type} (p : Prog _ (Plain G) α) :
    Common.fixed g (renamed (fun z => (route z).1) (fun z => (route z).2) p) = Common.fixed (routed g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
def realAt : Kernel (Beyond G) (Seen G) := fun c s => Common.fixed g (hosting (Masks.real G.Cᶜ none) c s)
theorem real_sides : Sides (sided g) (realAt g) := fun z t => by
  show Common.fixed g (_ <$> call (Sum.inl z)) = _
  rw [fx_map, fx_call, PMF.pure_map]; rfl
theorem fixed_right {α : Type} (p : Prog _ (Masks.Table G.N Spot Share) α) :
    Common.fixed g (p.via fun z => call (Sum.inr z)) = Common.fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_each {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : ∀ i, Common.fixed g (f i) = .pure (v i)) : Common.fixed g (each n f) = .pure v := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each, fx_bind, h 0, PMF.pure_bind, fx_bind, ih fun i => h i.succ, PMF.pure_bind]
    show PMF.pure (Fin.cons (v 0) (Fin.tail v)) = _
    rw [Fin.cons_self_tail]
def tableAt (x : Ask G) (j : Fin G.N) : Share :=
  if j ∈ (x.S ∩ G.Cᶜ).erase x.i then g (.inr (x.b, min x.i j, max x.i j)) else 0
def realAns (x : Ask G) : Share := x.pay + (∑ j with x.i < j, tableAt g x j - ∑ j with j < x.i, tableAt g x j)
theorem real_call (x : Ask G) (s : Seen G) (h : Masks.Passes G.Cᶜ none x s) :
    realAt g (.inr x) s = .pure (some (realAns g x), s.after x (realAns g x)) := by
  show Common.fixed g ((Masks.real G.Cᶜ none x s).via _) = _
  rw [fixed_right, Masks.real, if_pos h, fx_bind, fixed_each _ (v := tableAt g x) fun j => ?_, PMF.pure_bind]
  · rfl
  · unfold tableAt; split_ifs <;> rfl
theorem split_masks (m : Mem G) (k : Key G) (S : Finset (Party G)) (β pay) (p : Party G → Prop) [DecidablePred p] (hp : ¬ p k.i) :
    ∑ j ∈ S with p j, (if j ∈ S.erase k.i then maskAt (routed g) m k β j else 0) =
      ∑ j ∈ S ∩ G.C with p j, (if j ∈ S ∩ G.C then maskAt (sided g) m k β j else 0) +
        ∑ j with p j, tableAt g ⟨(k.kid, β), S, k.i, pay⟩ j := by
  have u (J : Finset (Party G)) (v : Party G → Share) : ∑ j ∈ J with p j, v j = ∑ j, if j ∈ J ∧ p j then v j else 0 := by
    rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [u, u, u, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h1 : p j
  · have ne : j ≠ k.i := fun e => hp (e ▸ h1)
    by_cases h2 : j ∈ S <;> by_cases h3 : j ∈ G.C <;>
      simp [h1, h2, h3, ne, maskAt, tableAt, routed_mask, (agree g).hAt]
  · simp [h1]
theorem answers_eq (m : Mem G) (t k a ct w c β K) : bare (routed g) t k a ct w c K +
    signed ct.S k.i (fun j => if j ∈ ct.S.erase k.i then maskAt (routed g) m k β j else 0) =
      realAns g ⟨(k.kid, β), ct.S, k.i, payAt (sided g) m t k a ct w c β K⟩ := by
  rw [realAns, signed, split_masks g m k ct.S β (payAt (sided g) m t k a ct w c β K) (k.i < ·) (lt_irrefl _),
    split_masks g m k ct.S β (payAt (sided g) m t k a ct w c β K) (· < k.i) (lt_irrefl _)]
  simp only [payAt, signed, bare, (agree g).hAt]
  abel
variable (A : Mat) (rho : Rho)
def Near'' (x : Mem G × Mid G) (y : (Mem G × Mid G) × Seen G) : Prop :=
  y.1 = x ∧ Traced (sided g) A x.1 x.2.log ∧ ∃ φ, Track x.1 x.2.log φ y.2
theorem left_step (x : Call G) (s t) (F F' : _ → ℝ≥0∞) (I : s.1.Inv) (h : Near'' g A s t)
    (bad : ∀ r s', ¬ s'.2.toKept.Apart → F (r, s') = 0) (hF : ∀ r s' t', Near'' g A s' t' → F (r, s') ≤ F' (r, t')) :
    mean (atFixed (routed g) (guard (dealing A)) rho A x s) F ≤ mean (askK (realAt g) A rho x t) F' := by
  obtain ⟨m, K⟩ := s
  obtain ⟨s', s⟩ := t
  obtain ⟨e1, tc, φ, tr⟩ := h
  dsimp only at e1 tc tr I
  subst e1
  by_cases hx : IsAnswer x
  · cases x with
    | answer t sd =>
      rcases cases_answer m t with ⟨a, ct, k, ha, hc, hk⟩ | h'
      · rw [ask_found A rho sd K ha hc hk (real_sides g), plain_found A rho sd _ ha hc hk (dealing A) rfl fun _ => rfl,
          blind_front (agree g)]
        refine mean_mono _ fun r hr => ?_
        have ex := (calm_front A k ct sd).ext K r hr
        have fr := (at_front (sided g) A k ct sd K r hr).2
        obtain ⟨_ | u, K1⟩ := r
        · exact hF _ _ _ ⟨rfl, tc.mono (List.Subset.refl _) ex.2.1 ex.2.2, φ, tr.mono (still_taken ..) ex.2.1⟩
        · simp only [Option.elim_some, bound, logged', (agree g).hAt]
          rw [fx_dealt, mean_pure, answers_eq]
          have kid := (found I ha hc hk).1
          have tc' : Traced (sided g) A m (logged' (sided g) k ct u.2.1 K1).log := by
            intro b ct' y β hb
            rcases List.mem_cons.1 hb with e | hb
            · obtain ⟨e1, e2⟩ := Prod.mk.inj e
              obtain ⟨e3, e4, e5⟩ := GIn.bind.inj (Sum.inl.inj e1)
              rw [e2, e3, e4, e5]
              refine ⟨k.grp, k.D, sd, kid ▸ Src.key I hk, rfl, ?_⟩
              rw [kid]
              exact ⟨fun j hj => List.mem_cons_of_mem _ ((fr u rfl).2 j hj), (fr u rfl).1, rfl⟩
            · obtain ⟨grp, D, sd', h1, h2, h3, h4⟩ := tc.mono (List.Subset.refl _) ex.2.1 ex.2.2 b ct' y β hb
              exact ⟨grp, D, sd', h1, h2, fun j hj => List.mem_cons_of_mem _ (h3 j hj), h4⟩
          by_cases ap : (logged' (sided g) k ct u.2.1 K1).toKept.Apart
          · have fit := tc'.fits I ap List.mem_cons_self
            have tr' : Track m (logged' (sided g) k ct u.2.1 K1).log φ s :=
              tr.mono ⟨rfl, List.Subset.refl _⟩ (List.Subset.trans ex.2.1 (List.subset_cons_self ..))
            have n := tr'.now I ha hc hk fit
            rw [if_pos fit, real_call g _ _ (tr'.passes _ n), mean_pure]
            exact hF _ _ _ ⟨rfl, tc', _, tr'.after _ _ n (spotted_now _ I ha hc hk u.2.1 K1) t _ _⟩
          · exact (bad _ _ ap).trans_le zero_le
      · rw [askK, served, answer_lost _ _ _ _ _ h', run_pure, PMF.pure_map, atFixed, answer_lost _ _ _ _ _ h', fx_pure,
          mean_pure, mean_pure]
        exact hF _ _ _ ⟨rfl, tc, φ, tr⟩
    | _ => exact hx.elim
  · rw [ask_calm A rho (real_sides g) x hx, mean_map, atFixed, atFixed, blind_step (agree g) rho A x hx]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨st, ex⟩ := calm_top A rho x hx _ r hr
    exact hF _ _ _ ⟨rfl, tc.mono st.2 ex.2.1 ex.2.2, φ, tr.mono st ex.2.1⟩
theorem left {I : Mem G → Prop} (L : Lasting I) (E : Event G) (p : Prog (Call G) Call.Reply (Forgery G)) :
    worth (atFixed (routed g) (guard (dealing A)) rho A) (ends (routed g) (guard (dealing A)) A (wins E) rho) p
        (.empty, .empty 0) ≤
      worth (askK (realAt g) A rho) (endsBy (realAt g) (guard (asking A)) A rho E) p ((.empty, .empty 0), .empty) := by
  have stay {K K' : Mid G} (l : K.log ⊆ K'.log) (b : ¬ K.toKept.Apart) : ¬ K'.toKept.Apart :=
    fun u => b fun x hx y hy => u x (l hx) y (l hy)
  refine (worth_le_bad (fun s t => I s.1 ∧ Near'' g A s t) (fun s => ¬ s.2.toKept.Apart)
    (fun x s d r hr => stay (dealing_grows A rho x s r hr) d) (fun f s d => ?_) (fun f s t h => ?_)
    (fun x s t F F' h bad hF => ?_) p).2 _ _ ⟨L.start, rfl, nofun, fun _ => (0, 0), Track.start _⟩
  · rw [ends_eq]
    exact mean_zero fun r hr => verdict_zero fun u => stay ((calm_checks A f).ext _ r hr).2.1 d u.1
  · obtain ⟨s', t⟩ := t
    obtain rfl : s' = s := h.2.1
    rw [ends_ask A rho (real_sides g), ends_eq, ends_eq]
    exact le_of_eq (congrArg (mean · _) ((blind_hooks (agree g) A).toHashes.checks blind_laws f s'.2))
  · refine le_trans (mean_mono _ fun r hr => ?_) (left_step g A rho x s t (fun r => if I r.2.1 then F r else 0) F'
      (L.inv _ h.1) h.2 (fun r s' b => ?_) fun r s' t' n => ?_)
    · rw [if_pos (fx_leaves _ (L.step _ _ _ (dealing A) rho A x s h.1) r hr)]
    · split_ifs; exacts [bad r s' b, rfl]
    · split_ifs with i
      exacts [hF r s' t' ⟨i, n⟩, zero_le]
end Flurry.Settle
