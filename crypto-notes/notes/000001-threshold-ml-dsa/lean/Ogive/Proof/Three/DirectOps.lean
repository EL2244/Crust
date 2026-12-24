import Ogive.Proof.Three.DirectInv
/-! # The steps on blocks, coins and Releases in both games -/
noncomputable section
namespace Ogive.Three.Proof.Directing
open Classical Finset Function Common Common.Hop Three.Front Naming
variable {Γ : Setting} {α : Type}

abbrev relive (β : Books Γ) (lv : Hash → Option (List Bool)) : Books Γ := { β with live := lv }
abbrev replace (e : Extra Γ) (pl : List (Hash × ℕ)) : Extra Γ := { e with placed := pl }
def lift (lv : Hash → Option (List Bool)) (pl : List (Hash × ℕ)) (y : Both Γ α × Written Γ) : Both Γ α × Written Γ := ((y.1.1, relive y.1.2.1 lv, replace y.1.2.2 pl), y.2)
variable {g : Table Γ} {A : Mat} {w : Written Γ} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {lv : Hash → Option (List Bool)} {pl : List (Hash × ℕ)}
  {v : Way} {i : Γ.Party} {P : Pool Γ} {pid d : Hash} {a K : ℕ}
theorem nd {p : Three.Code Γ α} (h : Only (fun _ => True) p) : NoDraw p := h.noDraw
theorem streams {S : Seats Γ} {c x} : Streams (fun _ => True) pid S c x := ⟨trivial, fun _ => trivial⟩

theorem lift_pure {y y' : Both Γ α} (h : (y', w) = lift lv pl (y, w)) : onG .split A g w (pure y') = (onG .split A g w (pure y)).map (lift lv pl) := by
  rw [onG_pure, onG_pure, PMF.pure_map, h]

/-! ## Commit -/
variable (g A w β e i P pid a K) in
def commitV (x : Hash × Pads Γ) : Both Γ (Option (Option (Hash × (Fin 64 → Γ.ρ.Half)))) :=
  let e := { e with next := update e.next (i, pid) (a + K) }
  (padsOf K x.2).elim (none, β, e) fun pad => if ∃ t : Fin 64, ∃ c, (t.val < K ∧ c ≠ P.p + 1) ∧ failV g A w P.S pid P.toss (a + t) c then (some none, β, e)
    else (some (some (x.1, pad)), { β with sent := update β.sent (i, pid, a) (some (K, x)) }, e)
theorem on_commit (s : Sane g) (hv : v.strings) : onG .split A g w (commit v A β e i P pid a K) = (commitLaw Γ).map fun x => (commitV g A w β e i P pid a K x, w) := by
  have (t : Fin 64) (c : Fin 3) : ∃ y, onG .split A g w (if t.val < K ∧ c ≠ P.p + 1 then drawnOf v A P.S pid P.toss (a + t) c else pure (some 0)) = .pure (y, w) ∧
      (y = none ↔ (t.val < K ∧ c ≠ P.p + 1) ∧ failV g A w P.S pid P.toss (a + t) c) := by
    split_ifs with h
    · obtain ⟨y, h₁, h₂⟩ := on_drawn (v := v) (A := A) (w := w) (S := P.S) (pid := pid) (toss := P.toss) (j := a + t) (c := c) s
      exact ⟨y, h₁, by simp [h, h₂]⟩
    · exact ⟨_, rfl, by simp [h]⟩
  choose y h₁ h₂ using this
  simp only [commit, hv, if_true, onG_bind, onG_sample, PMF.bind_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine congrArg _ (funext fun x => ?_)
  unfold commitV
  cases padsOf K x.2 with
  | none => rfl
  | some pad => simp only [Option.elim, onG_bind, onG_each _ _ _ _ fun t => onG_each _ _ _ _ (h₁ t), PMF.pure_bind, onG_pure, h₂]
theorem commitV_lift (x) : (commitV g A w (relive β lv) (replace e pl) i P pid a K x, w) = lift lv pl (commitV g A w β e i P pid a K x, w) := by
  unfold commitV lift
  cases padsOf K x.2 with
  | none => rfl
  | some pad => simp only [Option.elim]; split_ifs <;> rfl

/-! ## Open -/
theorem complete_same {cm sum} (s : Sane g) (h : ∀ t < K, ∀ c, Whole g A P.S pid P.toss (a + t) c) (β : Books Γ) :
    onG .split A g w (complete (direct 2) A (relive β lv) P pid a K cm sum) = onG .split A g w (complete parted A β P pid a K cm sum) := by
  have (v : Way) (t : Fin 64) : onG .split A g w (if t.val < K then each 3 (valueOf v A P.S pid P.toss (a + t)) else pure 0) =
      .pure (if t.val < K then valueV g A w P.S pid P.toss (a + t) else 0, w) := by
    split_ifs with c
    · exact onG_each _ _ _ _ fun q => on_value s (.inr (h _ c q))
    · rfl
  simp only [complete, show (direct 2).strings = true from rfl, show parted.strings = true from rfl, if_true, onG_bind, onG_each _ _ _ _ (this _)]
  rfl
theorem open_same {cm sum} (s : Sane g) (h : ∀ ct, ({ β with opens := update β.opens (i, pid, a) (some ⟨K, cm, sum, ct⟩) } : Books Γ).Complete P.S pid a K cm sum →
      ∀ t < K, ∀ c, Whole g A P.S pid P.toss (a + t) c) :
    onG .split A g w («open» (direct 2) A (relive β lv) (replace e pl) i P pid a K cm sum) = (onG .split A g w («open» parted A β e i P pid a K cm sum)).map (lift lv pl) := by
  unfold «open»
  by_cases c₁ : (β.sent (i, pid, a)).map (·.2.1) = some (cm P.p)
  · rw [if_pos c₁, if_pos c₁]
    simp only [onG_bind, PMF.map_bind]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun y => ?_))
    by_cases c₂ : ∀ z o, β.opens z = some o → o.ct = y.1 → z.2 = (pid, a) ∧ o = ⟨K, cm, sum, y.1⟩
    · rw [if_pos c₂, if_pos c₂]
      simp only [onG_bind, PMF.map_bind]
      refine congrArg _ (funext fun z => ?_)
      split_ifs with c₃ c₄ c₄
      · rw [onG_map, onG_map, PMF.map_comp, ← complete_same (lv := lv) s (h _ c₄) { β with opens := update β.opens (i, pid, a) (some ⟨K, cm, sum, y.1⟩) }]
        exact congrArg₂ PMF.map (funext fun _ => by simp only [lift, Function.comp]) (by simp only [relive])
      · exact absurd c₃ c₄
      · exact absurd c₄ c₃
      · exact lift_pure rfl
    · rw [if_neg c₂, if_neg c₂]; exact lift_pure rfl
  · rw [if_neg c₁, if_neg c₁]; exact lift_pure rfl

/-! ## Take, the coin and showings -/
theorem take_same {o sd} : onG .split A g w (take (relive β lv) (replace e pl) i P pid a K o sd) = (onG .split A g w (take β e i P pid a K o sd)).map (lift lv pl) := by
  simp only [take, onG_bind, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  cases sums K o.cm o.sum y.1 with
  | none => exact lift_pure rfl
  | some u => simp only [Option.elim]; split_ifs <;> exact lift_pure rfl
variable (g A w β e i P pid d) in
def coinR (c : Fin 3 → Key) : Both Γ Bool := if (β.live d).isSome ∧ update c (P.p + 1) 0 = update (coinV g A w pid P.S d) (P.p + 1) 0 then
  (true, β, { e with coined := update e.coined (i, d) (some c) }) else (false, β, e)
theorem on_coin {c} : onG .split A g w (coin β e i P pid d c) = .pure (coinR g A w β e i P pid d c, w) := by
  have own : Hop.eval (tab g A w) (own P.p (halves pid P.S d)) = update (coinV g A w pid P.S d) (P.p + 1) 0 := by
    rw [eval_own]; funext b; by_cases h : b = P.p + 1
    · subst h; simp
    · simp [h, coinV, update_of_ne h]
  unfold coin coinR
  by_cases l : (β.live d).isSome
  · rw [if_pos l, onG_map, onG_run _ _ _ _ (nd (only_own fun _ _ => only_halves fun _ => streams)), PMF.pure_map, own]; simp only [l, true_and]
  · rw [if_neg l, if_neg fun h => l h.1, onG_bind, onG_sec]; exact PMF.pure_bind ..
theorem coinR_lift {c} (h : (lv d).isSome = (β.live d).isSome) : (coinR g A w (relive β lv) (replace e pl) i P pid d c, w) = lift lv pl (coinR g A w β e i P pid d c, w) := by
  unfold coinR lift; simp only [h]; split_ifs <;> rfl
theorem shows_same {l value} : onG .split A g w (shows (relive β lv) (replace e pl) i P d l value) = (onG .split A g w (shows β e i P d l value)).map (lift lv pl) := by
  unfold shows
  by_cases c : (β.sealed (i, d)).isSome
  · simp only [c, if_true, onG_pure, PMF.pure_map]; split_ifs <;> rfl
  · rw [if_neg c, if_neg c]; simp only [onG_bind, onG_sec, PMF.pure_bind]; exact lift_pure rfl

/-! ## Release -/
theorem last_same {r x c pb lb y} {noted noted' : Resp → (Fin 3 → Key) → Books Γ} (hn : ∀ z k, noted' z k = relive (noted z k) lv)
    (h : ∀ q, Whole g A P.S x.pid x.toss x.j q) : onG .split A g w (lastRelease (direct 2) A (relive β lv) i P pid r x₀ d x c pb lb noted' y) =
      (onG .split A g w (lastRelease parted A β i P pid r x₀ d x c pb lb noted y)).map fun y => ((y.1.1, relive y.1.2 lv), y.2) := by
  have n (v : Way) (w : Written Γ) : onG .split A g w (each 3 fun q => if Hidden P.S q then nonceOf v A P.S x.pid x.toss x.j q else pure 0) =
      .pure (fun q => if Hidden P.S q then nonceV g A w P.S x.pid x.toss x.j q else 0, w) :=
    onG_each _ _ _ _ fun q => by split_ifs; exacts [on_nonce (.inr (h q)), rfl]
  have e₁ (k) : lastKeys (relive β lv) P d lb k = lastKeys β P d lb k := rfl
  have e₂ (β : Books Γ) : seals (relive β lv) P pid d lb = seals β P pid d lb := rfl
  have e₃ (s m) : unmasked (relive β lv) P d s m = unmasked β P d s m := rfl
  have e₄ (β : Books Γ) (s) : unsealed (relive β lv) P d s = relive (unsealed β P d s) lv := by simp only [unsealed]
  simp only [lastRelease, onG_bind, PMF.map_bind, n, PMF.pure_bind, onG_pure, PMF.pure_map, hn, e₁, e₂, e₄]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
  rw [onG_write, onG_write, e₃]
theorem release_same {r l n told} (h : ∀ c y, (β.closed d).getLast? = some c → c.st.places[n - 1]? = some y → ∀ q, Whole g A P.S y.2.1.pid y.2.1.toss y.2.1.j q) :
    onG .split A g w (release (direct 2) A (relive β lv) (replace e pl) i P r x₀ d l n told) = (onG .split A g w (release parted A β e i P r x₀ d l n told)).map (lift lv pl) := by
  simp only [release, show (direct 2).named = true from rfl, show parted.named = true from rfl, if_true, releaseByName, onG_bind, PMF.map_bind]
  refine congrArg _ (funext fun pb => congrArg _ (funext fun y => ?_))
  have same : ∀ c, Books.Releases { relive β lv with gave := update β.gave (i, d) (some ⟨n, told, pb.1, y.1.1, update y.1.2 P.p 0⟩) } P.S d n c ↔
    Books.Releases { β with gave := update β.gave (i, d) (some ⟨n, told, pb.1, y.1.1, update y.1.2 P.p 0⟩) } P.S d n c := fun _ => Iff.rfl
  simp only [same]
  generalize o : Option.filter _ ((β.closed d).getLast?.bind fun c => c.st.places[n - 1]?.map (c, ·.2)) = u
  rcases u with _ | ⟨c, x, pk⟩
  · exact lift_pure rfl
  · obtain ⟨c', h₁, h₂⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 o).1
    obtain ⟨z, h₃, h₄⟩ := Option.map_eq_some_iff.1 h₂
    have hx : z.2.1 = x := congrArg (·.2.1) h₄
    simp only [Option.elim, onG_bind, PMF.map_bind, onG_map]
    refine congrArg _ (funext fun lb => ?_)
    refine (congrArg (PMF.map _) (last_same (β := β) (lv := lv) (noted := fun z k => { β with gave := update β.gave (i, d) (some ⟨n, told, pb.1, z, k⟩) })
      (fun _ _ => rfl) (hx ▸ h _ z h₁ h₃))).trans ?_
    rw [PMF.map_comp, PMF.map_comp]; exact congrArg₂ PMF.map (funext fun _ => by simp only [lift, Function.comp]) rfl
end Ogive.Three.Proof.Directing
