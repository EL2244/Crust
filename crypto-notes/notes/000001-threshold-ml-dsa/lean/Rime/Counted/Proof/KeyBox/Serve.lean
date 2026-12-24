import Rime.Counted.Proof.KeyBox.Keys
import Rime.Counted.Proof.KeyBox.Price
import Rime.Counted.Proof.KeyBox.Step
import Rime.Counted.Proof.Signing.Stub
open Cost Rime.Counted.Protocol Rime.Keygen Rime.Masked
noncomputable section
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}

def joined (i : Party x.G) : List (SignerSet x.G) := (sets x.ρ.n x.ρ.t).filter (i ∈ ·.1)
theorem joined_le (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (joined i).length ≤ hold x := by
  have u : ((joined i).map fun S => S.1.erase i).toFinset ⊆ Finset.powersetCard (x.ρ.t - 1) (Finset.univ.erase i) := fun S hS => by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hS)
    have : i ∈ C.1 := by simpa using (List.mem_filter.1 hC).2
    exact Finset.mem_powersetCard.2 ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), by rw [Finset.card_erase_of_mem this, C.2]⟩
  have := Finset.card_le_card u
  have d : ((joined i).map fun S => S.1.erase i).Nodup := ((nodup_sets (n := x.ρ.n) (k := x.ρ.t)).filter _).map_on fun S p S' q e => by
    have p : i ∈ S.1 := by simpa using (List.mem_filter.1 p).2
    have q : i ∈ S'.1 := by simpa using (List.mem_filter.1 q).2
    exact Subtype.ext (by rw [← Finset.insert_erase p, e, Finset.insert_erase q])
  rw [List.toFinset_card_of_nodup d, List.length_map, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at this
  refine this.trans ?_
  unfold hold
  exact (by decide : ∀ ρ ∈ Rime.rows, (ρ.n - 1).choose (ρ.t - 1) ≤ if ρ.t < ρ.n then 6 else 1) _ h
instance [L : Lends E x φ] {i : Party x.G} [h : Ev E v i (sized b) c n] : Ev E v (joined i) (many (sized 6) (hold x))
    (Protocol.atParty (Protocol.fixed (joined (x := x)) 221) c) (n + 221 + 45) := ev_lists (joined_le L.row) hold_le h
theorem all_joined (i : Party x.G) (p : SignerSet x.G → Prop) : (∀ S : SignerSet x.G, i ∈ S.1 → p S) ↔ ∀ S ∈ joined i, p S := by
  simp [joined, mem_sets]
attribute [local irreducible] keyCheck shareOf image in
theorem act_load (i f k) : act (T := x.T) x.U x.dl lv s (.load i f k) = got s.piece >>= fun o => got o >>= fun p => got s.img >>= fun img =>
    got s.seen >>= fun q => must (Honest i ∧ s.shares i = none) >>= fun _ => once (if i ∈ x.U.1 then f else update f x.U p.2) fun f =>
      must ((∀ C ∈ held i, image q.2.2.2 (f C) = img C) ∧ ∀ S ∈ joined i, keyCheck x.ρ.nb x.ρ.nom x.ρ.tilt x.ρ.off (shareOf f i S)) >>= fun _ =>
        pure (true, { s with shares := update s.shares i (some (f, k)) }) := by
  simp only [← all_joined]; rfl
theorem load_step (x : Caps) : Made 60000 fun c => ∀ lv, Step x (α := Bool) (β := Party x.G × (PieceSet x.G → Pair) × (Party x.G → Key))
    (fun s y => act (T := x.T) x.U x.dl lv s (.load y.1 y.2.1 y.2.2)) (fun _ y => ∀ C, Slim 9 (y.2.1 C)) (fun _ _ => True) (loaded x) c := by
  apply Exists.intro; refine ⟨fun lv E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (both party (both pieces (sized 1296))) z (code z) := ⟨tight rfl, ⟨rfl, ok⟩, tight rfl⟩
    dsimp only; rw [act_load]
    apply ex_same (r := sized 2) (S := boxAt a j) (g := fun _ _ _ => trivial)
    · iterate 4 (apply ex_bind inferInstance; intro _)
      apply ex_must inferInstance; intro _
      apply ex_once (r' := pieces) (Ev.into (Ev.want (r := bySets (pairs 9)))); intro _ _
      infer_instance
    unfold loaded
    simp only [Price.at, sizes, wd_eq, imageSteps, shareSteps, checkSteps]
    rcases hold_cases x with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> simp only [e, sizes] <;> omega
  · exact Sized.out.trans (by decide +kernel)

variable {i e : Party x.G} {ks : Party x.G → Key} {u : Use}
theorem serves_own : serves 3 s i ks (.own u) = (Keygen.keyOf 3 s i).run >>= fun o => pure (x.W₀.prf.use (o.elim 0 (·.1)) u) :=
  (bind_bind _ _ _).trans (congrArg _ (funext fun o => by cases o <;> rfl))
theorem some_getD (p : Keygen.Low x.T α) (d : α) : (fun r : Option α => r.getD d) <$> (up p).run = p := (bind_bind _ _ _).trans (Sim.bind_ret p)
theorem serves_own' (h : 10 ≤ lv) : serves lv s i ks (.own u) = (starOf s i).run >>= fun o =>
    o.elim (pure (x.W₀.prf.use 0 u)) fun _ => typed u.Ans (call (Sum.inr (Cell.own i u))) := by
  simp only [serves, ownF, if_pos h]
  refine (bind_bind _ _ _).trans ((bind_bind _ _ _).trans (congrArg _ (funext fun o => ?_)))
  cases o; exacts [rfl, some_getD _ _]
theorem serves_pair : serves 3 s i ks (.pair e u) = if Honest e then (pairKeyOf 3 s (min i e) (max i e)).run >>= fun o =>
    pure (x.W₀.prf.use (o.getD 0) u) else pure (x.W₀.prf.use (ks e) u) := by
  simp only [serves, bothF, show must (T := x.T) True = pure () from if_pos trivial, pure_bind, Nat.reduceLeDiff, ↓reduceIte]
  congr 1; exact (bind_bind _ _ _).trans (congrArg _ (funext fun o => by cases o <;> rfl))
theorem serves_pair' (h : 10 ≤ lv) : serves lv s i ks (.pair e u) = if Honest e then (s.sent (min i e) (max i e)).elim (pure (x.W₀.prf.use 0 u))
    fun _ => typed u.Ans (call (Sum.inr (Cell.both (min i e) (max i e) u))) else pure (x.W₀.prf.use (ks e) u) := by
  simp only [serves, bothF, show must (T := x.T) True = pure () from if_pos trivial, pure_bind, if_pos h]
  congr 1; cases s.sent (min i e) (max i e); exacts [rfl, some_getD _ _]
instance {r} [h : Ev E v (if i ≤ e then i else e) r c n] : Ev E v (min i e) r c n := min_def i e ▸ h
instance {r} [h : Ev E v (if i ≤ e then e else i) r c n] : Ev E v (max i e) r c n := max_def i e ▸ h
abbrev Serves (x : Caps) (lv : ℕ) [_root_.Cost.Data β] (q : β → Ask x.G (Masked.Point x.ρ x.W)) (f : β → Use) (c : Code) : Prop :=
  ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j s (z : Party x.G × (Party x.G → Key)) y t, UseFits (f y) → boxAt a j s t →
    _root_.Cost.Ex E δ (lowPort θ φ) (pair (pair (code z) t) (code y)) (serves lv s z.1 z.2 (q y)) exact c
                  (blocks (f y) * (serving lv).op.at φ + (serving lv).req.at φ - 100)
theorem ownUse_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 9000 (Serves x lv .own id) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z y t l g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (both party (sized 1296)) z (code z) := ⟨tight rfl, tight rfl⟩
      have : Has use y (code y) := ⟨rfl, l⟩; have : Reads y (blocks y) := ⟨le_rfl⟩
      first | rw [serves_own] | rw [serves_own' (by decide)]
      refine Ex.mono (r := exact) (Ex.mono inferInstance Sub.out le_rfl) (fun _ _ => id) ?_
      simp only [serving, Price.at, keyFee, blockSteps, pick3_eq, id, Nat.mul_add, one_mul, zero_mul, mul_zero]; omega
    · exact Sized.out.trans (by decide +kernel)
theorem pairUse_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 12000 (Serves x lv (fun y : Party x.G × Use => .pair y.1 y.2) (·.2)) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z y t l g => ?_, ?_⟩
    · have := rowed E; have : Has _ s t := ⟨g⟩; have : Has (both party (sized 1296)) z (code z) := ⟨tight rfl, tight rfl⟩
      have : Has (both party use) y (code y) := ⟨tight rfl, rfl, l⟩; have : Reads y.2 (blocks y.2) := ⟨le_rfl⟩
      first | rw [serves_pair] | rw [serves_pair' (by decide)]
      refine Ex.mono (r := exact) (Ex.mono inferInstance Sub.out le_rfl) (fun _ _ => id) ?_
      simp only [serving, Price.at, blockSteps, pick3_eq, Nat.mul_add, one_mul, zero_mul, mul_zero]; omega
    · exact Sized.out.trans (by decide +kernel)
theorem ex_ora {z : Ora x.T} {t u : Val} (k : ℕ) (hk : k < 4) (e : code z = pair (num k) u.snd) (b : back θ z = z) (l : (code z).size ≤ φ.β + 2 ^ 23)
    (f : Few 10 z) (p : ∀ y, z ≠ .h (.description y)) : _root_.Cost.Ex E δ (lowPort θ φ) (pair t u) (base z) exact (askAt 0 (.pair (.num k) (.comp .snd .snd)))
      (7 + (code z).size + oraFee θ φ z + 5) :=
  have : k.size ≤ 2 := Nat.size_le.2 hk
  ex_base (y := z) (r := exact) (n := 7) ⟨_, _, rfl, e.symm, by omega⟩ (by
    rintro _ rfl; exact ⟨⟨b.symm ▸ ⟨rfl, l⟩, fun y g => absurd g (p y), f⟩, le_rfl⟩)
abbrev drop1 (c : Code) : Code := .comp c (.pair .fst (.comp .snd .snd))
theorem serves_made (x : Caps) (lv : ℕ) [Level lv] : Made 22000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j s (z : Party x.G × (Party x.G → Key)) t,
    boxAt a j s t → Vias E δ (askPort θ ((serving lv).at φ)) (lowPort θ φ) (pair (code z) t) (serves lv s z.1 z.2) c :=
  ⟨pick (.comp .fst .snd) [askAt 0 (.pair (.num 2) (.comp .snd .snd)), askAt 0 (.pair (.num 3) (.comp .snd .snd)), drop1 (ownUse_made x lv).code,
    drop1 (pairUse_made x lv).code] 0, fun E φ L θ δ a j s z t p => Vias.of (fun _ _ e => nomatch e.1) fun y u ⟨e, g, g'⟩ => by
    obtain rfl := Sum.inl.inj e
    have big : 200 ≤ (serving lv).req.at φ := by
      rcases Level.out (lv := lv) with rfl | rfl | rfl <;> simp only [serving, Price.at, pick3_eq] <;> omega
    cases y with
    | h y =>
      have a : (code (Ora.s y : Ora x.T)).size = (code (Ask.h y : Ask x.G (Masked.Point x.ρ x.W))).size + 2 := by
        change Nat.size 2 + 1 + (code y).size + 1 = Nat.size 0 + 1 + (code y).size + 1 + 2; simp only [sizes]; omega
      refine ⟨_, Ex.pick (k := 0) (m := 3) rfl rfl (ex_ora (z := .s y) 2 (by omega) rfl rfl (a ▸ le_trans (by omega) g) g' nofun), ?_⟩
      simp only [askPort, oraFee, serving, Rates.at, Price.at, back]; split_ifs <;> ring_nf <;> simp only [sizes] <;> omega
    | f y =>
      have a : (code (Ora.f y : Ora x.T)).size = (code (Ask.f y : Ask x.G (Masked.Point x.ρ x.W))).size + 1 := by
        change Nat.size 3 + 1 + (code y).size + 1 = Nat.size 1 + 1 + (code y).size + 1 + 1; simp only [sizes]; omega
      refine ⟨_, Ex.pick (k := 1) (m := 3) rfl rfl (ex_ora (z := .f y) 3 (by omega) rfl rfl (a ▸ le_trans (by omega) g) trivial nofun), ?_⟩
      simp only [askPort, oraFee, serving, Rates.at, Price.at, back, Heavy]; ring_nf; simp only [sizes, Bool.false_eq_true, if_false]; omega
    | own y =>
      have H := (ownUse_made x lv).spec E φ θ δ a j s z y t g' p
      exact ⟨_, Ex.pick (k := 2) (m := 3) rfl rfl (H.after (k := 5) rfl), by change _ ≤ _ * Price.at _ _ + Price.at _ _; simp only [sizes, id] at *; omega⟩
    | pair i y =>
      have H := (pairUse_made x lv).spec E φ θ δ a j s z (i, y) t g' p
      exact ⟨_, Ex.pick (k := 3) (m := 3) rfl rfl (H.after (k := 5) rfl), by change _ ≤ _ * Price.at _ _ + Price.at _ _; simp only [sizes] at *; omega⟩,
    Sized.out.trans (by decide +kernel)⟩
instance [Lends E x φ] [Level lv] [h : Ev E v (i, ks) (sized b) c n] [h' : Ev E v s (boxAt a j) c' n'] :
    Via E δ (lowPort θ φ) v (serves lv s i ks) (askPort θ ((serving lv).at φ)) (.pair c c') (Level.code (@serves_made x lv)) (n + n' + 1) :=
  Via.of (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ g.1 ▸ (Level.spec (@serves_made x lv)) E φ θ δ a j s (i, ks) _ g'

theorem act_request (i l b y) : act (T := x.T) x.U x.dl lv s (.request i l b y) = got s.group >>= fun G => got (s.shares i) >>= fun p =>
    Keygen.keyOf lv s i >>= fun k => once (Rime.room (s.log.map (G.gid, ·)) G.gid) fun r => up ((Masked.step G ⟨i, k.2, p.1⟩ { r with offer := b && r.offer } y
      (s.links (i, l))).via (serves lv s i p.2)) >>= fun o => once { s with links := update s.links (i, l) o.2.1 } fun s : Box' x.T =>
        pure ((o.1, o.2.2), { s with log := o.2.2.map (i, ·) ++ s.log }) := rfl
theorem raised_at (p : Price) (a β cell call bit : ℕ) :
    Price.at { p with a := p.a + a, β := p.β + β, cell := p.cell + cell, call := p.call + call, bit := p.bit + bit } φ =
      p.at φ + a + β * φ.β + cell * φ.cell + call * φ.call + bit * φ.bit := by
  simp only [Price.at]; ring
theorem asked_at : (asked x lv).at φ = (served lv (stepPrice x.ρ)).at φ + 26000000 + 16 * φ.β + 40 * φ.cell + pick3 lv 1 0 0 * φ.call +
    pick3 lv 267 0 0 * φ.bit := raised_at ..
theorem request_step (x : Caps) (lv : ℕ) [Level lv] : Made 430000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j s
    (y : Party x.G × (ℕ × ℕ) × Bool × Masked.Req x.ρ x.W) t, j < 2 ^ 290 → (code y).size ≤ φ.β + 2 ^ 10 → boxAt a j s t →
    _root_.Cost.Ex E δ (lowPort θ φ) (pair (code y) t) (act (T := x.T) x.U x.dl lv s (.request y.1 y.2.1 y.2.2.1 y.2.2.2)).run
                  (maybe (both (coded fun r : Option _ × List (Note x.G) => (code r.2).size ≤ φ.β + 2 ^ 21 ∧ r.2.length ≤ 2) (boxAt a (j + 1)))) c ((asked x lv).at φ) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ a j s z t hj ok g => ?_, ?_⟩
  · have := rowed E; have : Has _ s t := ⟨g⟩
    have : Has (both party (both (sized (φ.β + 2 ^ 10)) (both (sized 2) (sized (φ.β + 2 ^ 10))))) z (code z) :=
      ⟨tight rfl, ⟨rfl, (le_pair (le_pair ok).2).1⟩, tight rfl, rfl, (le_pair (le_pair (le_pair ok).2).2).2⟩
    have : wd (2 * j) ≤ 292 := wd_eq _ ▸ Nat.succ_le_succ (Nat.size_le.2 (by omega))
    rw [act_request]
    apply Ex.mono (hr := fun _ _ => id)
    · iterate 3 (apply ex_bind inferInstance; intro _)
      apply ex_once (r' := roomAt) inferInstance; intro _ _
      apply ex_bind inferInstance; intro o
      apply ex_once (r' := boxAt a j) inferInstance; intro _ _
      exact ex_pure (ev_both ((Ev.codes (x := o.a.1) (y := o.a.2.2) inferInstance (Ev.into (r' := sized (φ.β + 2 ^ 21)) inferInstance)).as
        fun _ q => ⟨q, o.ok.2.2.1.1 ▸ o.ok.2.2.1.2, o.ok.2.2.2.1⟩) (set_log inferInstance Ev.want))
    rw [served_at, asked_at]
    simp only [Price.at, sizes, keyFee, Nat.add_mul]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.KeyBox
