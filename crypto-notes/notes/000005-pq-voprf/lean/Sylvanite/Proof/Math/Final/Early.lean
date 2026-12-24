import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Spec.Final.RedEarly
/-! Generating keys early changes nothing. -/
open ENNReal
namespace Sylvanite

/-- A coin that an oracle tosses once may be tossed before the run. -/
theorem Comp.run_early {Q : Type} {R : Q → Type} {α σ κ : Type} {h : ∀ q, σ → PMF (R q × σ)}
    {h' : κ → ∀ q, σ → PMF (R q × σ)} (K : PMF κ) (used : σ → Prop)
    (hu : ∀ q s, used s → (∀ k, h' k q s = h q s) ∧ ∀ o ∈ (h q s).support, used o.2)
    (step : ∀ q s, (∀ k, h' k q s = h q s) ∨
      (h q s = K.bind (h' · q s) ∧ ∀ k, ∀ o ∈ (h' k q s).support, used o.2))
    (c : Comp Q R α) (s : σ) : c.run h s = K.bind fun k => c.run (h' k) s := by
  have late : ∀ (c : Comp Q R α) k s, used s → c.run h s = c.run (h' k) s := fun c k s hs =>
    Comp.run_congr used (fun q s e => (hu q s e).2) (fun q s e => ((hu q s e).1 k).symm) c s hs
  induction c generalizing s with
  | pure a => simp
  | query q k ih =>
    simp only [Comp.run_query]
    rcases step q s with e | ⟨e, e'⟩
    · simp only [e, ih]; exact PMF.bind_comm ..
    · rw [e, PMF.bind_bind]
      exact congrArg _ (funext fun x => bind_congr_support _ fun o ho => late _ _ _ (e' x o ho))
  | sample p k ih => simp only [Comp.run_sample, ih]; exact PMF.bind_comm ..

namespace Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α τ : Type}

theorem Model.at_serve {G σ : Type} {RG : G → Type} (H : ∀ q, R q)
    (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ) (h : ∀ q, σ → Comp Q R (RG q × σ))
    (A : M.Adv G RG α) (s : σ) : serve (M := M.at H e t₀) h A s = serve (M := M) h A s := by
  unfold serve; congr 1; funext q s; cases q <;> rfl

/-- The same for honest parties under a fixed function. -/
theorem Model.serve_early_coin {G σ κ : Type} {RG : G → Type} {H : ∀ q, R q}
    (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ) {h : ∀ q, σ → Comp Q R (RG q × σ)}
    {h' : κ → ∀ q, σ → Comp Q R (RG q × σ)} (K : PMF κ) (used : σ → Prop)
    (hu : ∀ q s, used s → (∀ k, h' k q s = h q s) ∧ ∀ o ∈ ((h q s).eval H).support, used o.2)
    (step : ∀ q s, (∀ k, h' k q s = h q s) ∨
      ((h q s).eval H = K.bind (fun k => (h' k q s).eval H) ∧
        ∀ k, ∀ o ∈ ((h' k q s).eval H).support, used o.2))
    (A : M.Adv G RG α) (s : σ) :
    (M.at H e t₀).run (serve h A s) = K.bind fun k => (M.at H e t₀).run (serve (h' k) A s) := by
  have ex : ∀ (h : ∀ q, σ → Comp Q R (RG q × σ)) q s, exec (M := M.at H e t₀)
      (fun q s => hon (h q s)) (.inr q) s = ((h q s.1).eval H).map fun o => (o.1, o.2, s.2) :=
    fun h q s => by simp only [exec]; rw [at_hon', PMF.map_comp]; rfl
  simp only [at_run, serve_eq_drive]
  have := run_early (h := exec (M := M.at H e t₀) fun q s => hon (h q s))
    (h' := fun k => exec (M := M.at H e t₀) fun q s => hon (h' k q s)) K (fun x => used x.1) ?_ ?_
    A (s, t₀)
  · refine (congrArg _ (run_drive (M := M.at H e t₀) _ A s t₀)).trans ?_
    rw [this, PMF.map_bind, PMF.map_bind]
    exact congrArg _ (funext fun k => congrArg _ (run_drive (M := M.at H e t₀) _ A s t₀).symm)
  · rintro (q | q) s hs
    · refine ⟨fun _ => rfl, fun o ho => ?_⟩
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact hs
    · refine ⟨fun k => by rw [ex, ex, (hu q _ hs).1], fun o ho => ?_⟩
      rw [ex] at ho
      obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact (hu q _ hs).2 o ho'
  · rintro (q | q) s
    · exact .inl fun _ => rfl
    · refine (step q s.1).imp (fun a k => by rw [ex, ex, a]) fun a => ⟨?_, fun k o ho => ?_⟩
      · simp only [ex, a.1, PMF.map_bind]
      · rw [ex] at ho
        obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        exact a.2 k o ho'

namespace Scheme
variable (S : Scheme Q R Leak)

/-- Every seed is fresh. -/
def Fresh : Prop := ∀ m l, S.derive m l = coin S.seed

theorem fresh_fresh : S.fresh.Fresh := fun _ _ => rfl
theorem early_none : S.preset (fun _ => none) = S.servers := by
  funext q s; cases q <;> rfl

variable {S} {H : ∀ q, R q}

theorem newSeed_keys {src s o} (ho : o ∈ ((S.newSeed src s).eval H).support) :
    o.2.keys = s.keys ∧ o.2.sessions = s.sessions := by
  rcases src with _ | ⟨j, l⟩
  · simp [newSeed] at ho; obtain ⟨a, -, rfl⟩ := ho; exact ⟨rfl, rfl⟩
  · simp only [newSeed] at ho
    split_ifs at ho
    · simp at ho; subst ho; exact ⟨rfl, rfl⟩
    · simp at ho; obtain ⟨a, b, -, c, -, rfl⟩ := ho; exact ⟨rfl, rfl⟩

theorem onKey_state {β} {s : S.Servers} {i} {d : β} {c o}
    (ho : o ∈ ((S.onKey s i d c).eval H).support) : o.2 = s := by
  unfold onKey at ho
  split at ho <;> simp at ho
  · obtain ⟨a, -, rfl⟩ := ho; rfl
  · subst ho; rfl

/-- Only `key` changes the list of keys, and it appends one entry. -/
theorem early_keys {ks q s o} (ho : o ∈ ((S.preset ks q s).eval H).support) :
    (q.wKey = 0 ∧ o.2.keys = s.keys) ∨ (q.wKey = 1 ∧ ∃ k, o.2.keys = s.keys ++ [k] ∧
      ∀ x, ks s.keys.length = some x → k = none ∨ k = x.2) := by
  cases q with
  | key src =>
    refine .inr ⟨rfl, ?_⟩
    simp only [preset, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨_ | seed, s'⟩, h1, h2⟩ := ho
    · simp at h2; subst h2; exact ⟨none, by rw [← (newSeed_keys h1).1], fun _ _ => .inl rfl⟩
    · simp only [eval_bind, PMF.mem_support_bind_iff] at h2
      obtain ⟨k, h3, h2⟩ := h2
      simp at h2; subst h2
      refine ⟨k.2, by rw [← (newSeed_keys h1).1], fun x hx => .inr ?_⟩
      rw [hx] at h3; simp at h3; rw [h3]
  | start i t xs =>
    simp only [preset, servers, eval_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, h1, h2⟩ := ho
    simp at h2; subst h2; exact .inl ⟨rfl, by rw [← onKey_state h1]⟩
  | finish j r =>
    simp only [preset, servers] at ho
    split at ho <;> simp at ho
    · obtain ⟨a, b, c, -, rfl⟩ := ho; exact .inl ⟨rfl, rfl⟩
    · subst ho; exact .inl ⟨rfl, rfl⟩
  | _ =>
    simp only [preset, servers] at ho
    exact .inl ⟨rfl, by rw [onKey_state ho]⟩

theorem early_length {ks q s o} (ho : o ∈ ((S.preset ks q s).eval H).support) :
    o.2.keys.length = s.keys.length + q.wKey := by
  rcases early_keys ho with ⟨a, b⟩ | ⟨a, k, b, -⟩ <;> simp [a, b]

/-- A fresh seed is refused, or independent of the new state. -/
theorem Fresh.newSeed (hS : S.Fresh) (src s) : S.newSeed src s = .pure (none, s) ∨
    ∃ ν : PMF S.Servers, (S.newSeed src s).eval H = ν.bind fun s' => S.seed.map (some ·, s') := by
  rcases src with _ | ⟨j, l⟩
  · exact .inr ⟨PMF.pure s, by simp [Scheme.newSeed]⟩
  · simp only [Scheme.newSeed]
    split_ifs
    · exact .inl rfl
    · refine .inr ⟨(ro (fun _ => S.master) j s.masters).map fun o =>
        { s with masters := o.2, labels := (j, l) :: s.labels }, ?_⟩
      simp [hS _ _, Function.comp_def, PMF.map]

variable (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)

/-- Key number `i` may be generated first. -/
theorem serve_early_one (hS : S.Fresh) {ks} {i : ℕ} (hi : ks i = none)
    (A : M.Adv Srv (Srv.Ans Leak) α) (s : S.Servers) :
    (M.at H e t₀).run (serve (S.preset ks) A s) = (S.make.eval H).bind fun k =>
      (M.at H e t₀).run (serve (S.preset (Function.update ks i (some k))) A s) := by
  have ne : ∀ q (s : S.Servers), s.keys.length ≠ i → ∀ k,
      S.preset (Function.update ks i (some k)) q s = S.preset ks q s := fun q s h k => by
    cases q <;> simp only [preset, Function.update_of_ne h]
  refine serve_early_coin e t₀ _ (fun s => i < s.keys.length)
    (fun q s hs => ⟨ne q s hs.ne', fun o ho => by rw [early_length ho]; omega⟩) (fun q s => ?_) A s
  by_cases h : s.keys.length = i
  swap; · exact .inl (ne q s h)
  cases q with
  | key src =>
    rcases hS.newSeed (H := H) src s with e | ⟨ν, e⟩
    · exact .inl fun k => by simp [preset, e]
    · refine .inr ⟨?_, fun k o ho => by rw [early_length ho, h]; simp [Srv.wKey]⟩
      simp only [preset, eval_bind, e, h, hi, Function.update_self, make, eval_coin, PMF.bind_bind,
        PMF.bind_map, Function.comp_def, Option.elim, pure_def, eval_pure, PMF.pure_bind,
        PMF.bind_const]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun a => PMF.bind_comm ..)
  | _ => exact .inl fun _ => rfl

theorem keys_length {u ks} (h : ks ∈ ((S.keys u).eval H).support) : ks.length = u := by
  induction u generalizing ks with
  | zero => simpa [keys] using h
  | succ n ih =>
    simp only [keys, eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨a, h1, b, -, h2⟩ := h
    simp at h2; simp [h2, ih h1]

theorem serve_early_at (hS : S.Fresh) (u : ℕ) (A : M.Adv Srv (Srv.Ans Leak) α) (s : S.Servers) :
    (M.at H e t₀).run (serve S.servers A s) = ((S.keys u).eval H).bind fun ks =>
      (M.at H e t₀).run (serve (S.preset (ks[·]?)) A s) := by
  induction u with
  | zero => simp [keys, early_none]
  | succ n ih =>
    rw [ih]
    simp only [keys, eval_bind, PMF.bind_bind, pure_def, eval_pure, PMF.pure_bind]
    refine bind_congr_support _ fun ks hk => ?_
    rw [serve_early_one e t₀ hS (i := ks.length) (by simp)]
    congr 1; funext k; congr 3; funext n
    by_cases h : n = ks.length
    · subst h; simp
    · rw [Function.update_of_ne h]
      rcases Nat.lt_or_gt_of_ne h with h | h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_eq_none h.le, List.getElem?_eq_none (by simpa using h)]

/-- **Keys may be generated first**, from independent seeds. -/
theorem serve_early {ok} (hM : M.Pointwise ok) (hS : S.Fresh) (u : ℕ)
    (A : M.Adv Srv (Srv.Ans Leak) α) (s : S.Servers) :
    M.run (serve S.servers A s) =
      M.run (hon (S.keys u) >>= fun ks => serve (S.preset (ks[·]?)) A s) :=
  hM.run_eq fun H _ _ e t => by rw [at_run_hon_bind]; simpa only [at_serve] using serve_early_at (H := H) e t hS u A s

/-! ### References of fresh keys -/

variable (S) in
/-- Both keys exist and have one reference. -/
def Clash (x y : S.Minted) : Prop := ∃ a b, (x.2, y.2) = (some a, some b) ∧ S.ref a.1 = S.ref b.1

theorem ex_keys_sum (f : S.Minted → ℝ≥0∞) (u : ℕ) :
    Ex ((S.keys u).eval H) (fun ks => (ks.map f).sum) = u * Ex (S.make.eval H) f := by
  induction u with
  | zero => simp [keys, ex_pure]
  | succ n ih =>
    simp only [keys, eval_bind, ex_bind, pure_def, eval_pure, ex_pure, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, ex_add, ex_const, ih]
    push_cast; ring

theorem pr_clash_list (K : PMF S.Minted) (ks : List S.Minted) :
    Pr K (fun k => ∃ x ∈ ks, S.Clash x k) ≤ (ks.map fun x => Pr K (S.Clash x)).sum := by
  induction ks with
  | nil => simp [Pr]
  | cons a l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (Privacy.Pr_or ..).trans (add_le_add le_rfl ih)

theorem keys_clash_at (u : ℕ) :
    Pr ((S.keys u).eval H) (fun ks => ¬ ks.Pairwise fun x y => ¬ S.Clash x y) ≤
      u.choose 2 * Ex (S.make.eval H) fun x => Pr (S.make.eval H) (S.Clash x) := by
  classical
  induction u with
  | zero => rw [pr_eq_zero (by simp [keys])]; exact zero_le
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_mul,
      ← ex_keys_sum]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [pr_eq_ex ((S.keys n).eval H), ← ex_add]
    simp only [keys, eval_bind, pr_bind_ex]
    refine ex_mono _ fun ks _ => ?_
    split_ifs with h
    swap
    · exact (ex_le_of_le _ fun _ _ => Privacy.Pr_le_one ..).trans le_add_self
    · rw [add_zero]
      refine le_trans ?_ (pr_clash_list _ ks)
      rw [pr_eq_ex]
      refine ex_mono _ fun k _ => ?_
      split_ifs with h'
      · exact Privacy.Pr_le_one ..
      · rw [pr_eq_zero]
        intro a ha
        simp at ha; subst ha
        rw [not_not]
        simpa [List.pairwise_append, h] using h'

/-- Among `u` fresh keys, two have one reference with probability at most `ε` for each pair. -/
theorem keys_fresh {ok} (hM : M.Pointwise ok) {ε} (h : S.FreshCore M ε) (u : ℕ) :
    Pr (M.run (hon (S.keys u))) (fun ks => ¬ ks.Pairwise fun x y => ¬ S.Clash x y)
      ≤ u.choose 2 * ε := by
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← add_zero (_ * _)]
  refine hM.pr_le_mul fun H _ _ e t => ?_
  rw [at_run_hon, at_run_hon, add_zero]
  refine (keys_clash_at u).trans (le_of_eq ?_)
  congr 1
  show _ = Pr ((S.make >>= fun k => S.make >>= fun k' => .pure (k.2, k'.2)).eval H) _
  rw [eval_bind, pr_bind_ex]
  congr 1; funext x
  rw [eval_bind]
  exact (Privacy.Pr_map (S.make.eval H) (fun k' : S.Minted => (x.2, k'.2))
    fun o => ∃ a b, o = (some a, some b) ∧ S.ref a.1 = S.ref b.1).symm

end Scheme
end Final
end Sylvanite
