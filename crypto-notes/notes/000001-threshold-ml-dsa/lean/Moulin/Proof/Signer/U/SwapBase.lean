import Common.Hops.Proof.Tools
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.U.SwapStep
open Common Common.Hop Shared.Games.Lifted Shared.Gauss
noncomputable section
namespace Moulin.Proof.Firm.Swap
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.Dither
open Common.Hop (val)
open Common (Game)
open Shared.Gauss.Numbers (coin)
open scoped ENNReal

theorem on_scaled (T : Tools) {I Q α σ τ : Type} {R : Q → Type} {f : Common.P (I × σ)} {h : (x : Q) → σ → Common.P (R x × σ)}
    {l : α → σ → Common.P Bool} {f' : Common.P (I × τ)} {h' : (x : Q) → τ → Common.P (R x × τ)} {l' : α → τ → Common.P Bool} (B : I → Prog Q R α) {c : ℝ}
    (hc : 0 ≤ c) (le : ∀ g, mean (fixed g f) (fun y => val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (B y.1) y.2) ≤
      .ofReal c * mean (fixed g f') fun y => val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l' a s) true) (B y.1) y.2) :
    (Game.on (fun _ : Bytes => unif Out) f h l).chance B ≤ c * (Game.on (fun _ : Bytes => unif Out) f' h' l').chance B := by
  have a := T.fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) f h l B
  have b := T.fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) f' h' l' B
  have := a.2.2 (play f h l B) (play f' h' l' B) (pure false) (.ofReal c) 0 ENNReal.ofReal_ne_top ENNReal.zero_ne_top
    fun g => by rw [a.1 g, b.1 g]; exact le_add_right (le_add_right (le g))
  rw [a.2.1, b.2.1]
  simpa [lazy_pure, ENNReal.toReal_ofReal hc] using this
theorem val_mul {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (c : ℝ≥0∞) (fin : α → σ → ℝ≥0∞)
    (p : Prog Q R α) (s : σ) : val h (fun a s => c * fin a s) p s = c * val h fin p s := Core.avg_mul ..

variable (code : Row → PK → Vec 6 Fq → Code) (g : Bytes → Out) (A : Mat) (T : Vec 6 Fq) (t : Attempts) (set : Cover) (l : Picks)
def lawOf (x : Chain.Ask) (σ : State × Picks) : PMF (x.Reply × State × Picks) := fixed g (listing (reply code) noted x σ)
theorem law_f (y σ) : lawOf code g (.f y) σ = PMF.pure (rd g σ.1.set y, σ) := by
  simp only [lawOf, listing, reply, fixed_map', Dither.fixed_read, PMF.pure_map]; rfl
theorem law_opens (cls rho) : lawOf code g (.opens cls rho) (⟨A, T, none, t, set⟩, l) =
    PMF.pure (some T, ⟨A, T, some (cls, rho), t, set⟩, l) := by
  simp only [lawOf, listing, reply, if_true]; rfl
theorem law_named (cls rho n) : lawOf code g (.opens cls rho) (⟨A, T, some n, t, set⟩, l) =
    PMF.pure (none, ⟨A, T, some n, t, set⟩, l) := by
  simp only [lawOf, listing, reply, reduceCtorEq, if_false]; rfl
theorem noted_none (u s) : noted (.use u) none s l = l := by cases u <;> rfl
theorem law_unnamed (u) : lawOf code g (.use u) (⟨A, T, none, t, set⟩, l) = PMF.pure (none, ⟨A, T, none, t, set⟩, l) :=
  congrArg (fun l' => PMF.pure ((none : (Ask.use u).Reply), (⟨A, T, none, t, set⟩ : State), l')) (noted_none l u _)
theorem law_use (u n) : lawOf code g (.use u) (⟨A, T, some n, t, set⟩, l) =
    (ans (code n.1.row ⟨n.2, A, high T⟩ T) g u (t, set)).map fun o =>
      (o.1, ⟨A, T, some n, o.2.1, o.2.2⟩, noted (.use u) o.1 ⟨A, T, some n, o.2.1, o.2.2⟩ l) := by
  obtain ⟨cls, rho⟩ := n
  simp only [lawOf, listing, reply, ans, fixed_map', PMF.map_comp, State.pk]
  congr 1
  funext o; cases o <;> rfl
theorem both_pure (pk o) : ∃ x, fixed g (both set pk o) = PMF.pure x := by
  have one (m s) : NoDraw (point (Chain.read set) pk m s) := noDraw_bind (Core.noDraw_verify (noDraw_read _) _ _ _)
    fun _ => noDraw_bind (Core.noDraw_recompute (noDraw_read _) _ _ _) fun _ => trivial
  refine ⟨_, fixed_eval g ?_⟩
  unfold both; cases o.1
  · trivial
  · exact noDraw_bind (one ..) fun _ => noDraw_bind (one ..) fun _ => trivial

def Staged (t t' : Attempts) : Prop := ∀ no i, (t.get no i).map (·.stage) = (t'.get no i).map (·.stage)
variable {t} {t' : Attempts}
theorem noted_congr (h : Staged t t') (x v n) : noted x v ⟨A, T, n, t, set⟩ l = noted x v ⟨A, T, n, t', set⟩ l := by
  rcases x with y | _ | (_ | ⟨no, i, m, aw, sh⟩ | _ | _) <;> try rfl
  rcases v with _ | w
  · rfl
  have := h no i
  simp only [noted]
  rcases e : t.get no i with _ | ⟨_, _, _, _, _, _, a⟩ <;> rcases e' : t'.get no i with _ | ⟨_, _, _, _, _, _, b⟩ <;>
    rw [e, e'] at this <;> cases this
  all_goals rcases a with _ | ⟨_, _, _ | _⟩ | _ | _ <;> rfl
theorem Staged.new (h : Staged t t') {p} (n : New t' l p) : New t l p := fun e he ep τ hτ => by
  have := h e.1.1 e.1.2
  rw [Option.mem_def.1 hτ] at this
  obtain ⟨τ', a, b⟩ := Option.map_eq_some_iff.1 this.symm
  exact (show τ'.stage = τ.stage from b) ▸ n e he ep τ' a
theorem Staged.symm (h : Staged t t') : Staged t' t := fun no i => (h no i).symm
theorem fill_stage {κ : Kernel} (K : ∀ i, Keeps (κ i)) {b u : Blocks} (hu : u ∈ (fillL κ b).support) (no i) :
    (getL u no i).map (·.stage) = (getL b no i).map (·.stage) := by
  induction b generalizing u with
  | nil => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; rfl
  | cons a b ih =>
    simp only [fillL, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hu
    obtain ⟨v, hv, w, hw, rfl⟩ := hu
    rw [get_cons, get_cons]
    split_ifs
    · exact congrArg some (K i _ _ (Core.mem_support_each hv i))
    · exact ih hw
theorem fill_staged {κ : Kernel} (K : ∀ i, Keeps (κ i)) {u : Attempts} (hu : u ∈ (fillT κ t).support) : Staged u t := by
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  exact fill_stage K hb

theorem coin_false {ρ : ℝ} (h : ρ ≤ 369 / 500) : ENNReal.ofReal (131 / 500) ≤ coin ρ false := by
  change _ ≤ 1 - min (ENNReal.ofReal ρ) 1
  refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ..)) ?_
  refine (add_le_add le_rfl ((min_le_left ..).trans (ENNReal.ofReal_le_ofReal h))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
theorem coin_true : coin (131 / 500) true = ENNReal.ofReal (131 / 500) :=
  min_eq_left (ENNReal.ofReal_le_one.2 (by norm_num))
variable {r : Row} (low : ∀ gv, rate r gv ≤ 369 / 500) (s : Pair)
include low
theorem ahead_gn (i τ) (h : ¬ τ.stage matches .done) :
    ENNReal.ofReal (131 / 500) ≤ mean (ahead r s A i τ) fun a => if a.gn = 1 then 0 else 1 := by
  have one (w p gv) : ENNReal.ofReal (131 / 500) ≤ mean (coins r s A i τ w p gv) fun a => if a.gn = 1 then 0 else 1 := by
    simp only [coins, mean_bind, mean_map]
    exact (coin_false (low gv)).trans (le_of_eq_of_le (by simp) (ENNReal.le_tsum false))
  unfold ahead
  split
  · rw [mean_pure]; exact (ENNReal.ofReal_le_one.2 (by norm_num)).trans_eq (if_neg (by simp [strip])).symm
  · rw [mean_bind]; exact (mean_const _ _).ge.trans (mean_mono _ fun gv _ => one ..)
  · exact one ..
  · rename_i e; rw [e] at h; exact (h rfl).elim
theorem unhidden (k : (Dither.keys t.blocks).Nodup) {p} (n : New t l p) :
    ENNReal.ofReal (131 / 500) ≤ mean (fillT (ahead r s A) t) fun u => if Hidden u l p then 0 else 1 := by
  have all (h : ∀ u ∈ (fillT (ahead r s A) t).support, ¬ Hidden u l p) :
      ENNReal.ofReal (131 / 500) ≤ mean (fillT (ahead r s A) t) fun u => if Hidden u l p then 0 else 1 :=
    (ENNReal.ofReal_le_one.2 (by norm_num)).trans ((mean_const _ _).ge.trans (mean_mono _ fun u hu => (if_neg (h u hu)).ge))
  cases he : l.find? (·.2 = p) with
  | none => exact all fun u _ ⟨e, h, _⟩ => by rw [he] at h; cases h
  | some e =>
    cases hτ : t.get e.1.1 e.1.2 with
    | none =>
      refine all fun u hu ⟨e', h, τ, h', _⟩ => ?_
      obtain rfl : e = e' := Option.some.inj (he.symm.trans h)
      have := fill_staged (keeps_ahead r s A) hu e.1.1 e.1.2
      rw [hτ, Option.mem_def.1 h'] at this; cases this
    | some τ =>
      have mem : e.1.1 ∈ Dither.keys t.blocks := by_contra fun m => by rw [get_eq, (get_none _).2 m] at hτ; cases hτ
      rw [fillT, mean_map, focus k hτ]
      refine (ahead_gn A low s e.1.2 τ (n e (List.mem_of_find?_eq_some he) (by simpa using List.find?_some he) τ hτ)).trans
        (mean_mono _ fun a _ => (mean_const _ _).ge.trans (mean_mono _ fun u hu => le_of_eq (if_congr ?_ rfl rfl)))
      have get : Attempts.get ⟨putL u e.1.1 e.1.2 a, t.mus⟩ e.1.1 e.1.2 = some a := get_put (by rwa [keys_fill hu]) ..
      simp only [Hidden, he, Option.mem_def, Option.some.injEq, exists_eq_left', get]
end Moulin.Proof.Firm.Swap
