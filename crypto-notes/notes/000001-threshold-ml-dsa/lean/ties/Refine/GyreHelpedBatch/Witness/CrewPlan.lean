import Refine.GyreHelpedBatch.Witness.Sound
import Refine.GyreHelpedBatch.Witness.Engine
import Refine.GyreHelpedBatch.Proof.HonestShape
/-! # A path of true answers through the plan of a batch

Two helpers with no corrupt one hold the same values. A path answers each node truly and takes its coins from a list `γ`. -/
set_option maxRecDepth 100000
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.Crew
open Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open Polynomial hiding ofFn
open List (ofFn)
open gyre_helped.wire (Abort)

variable {α β : Type}
def up : Fq →ₗ[Fq] (Fin 1 → Fq) := LinearMap.pi fun _ => LinearMap.id
def down : (Fin 1 → Fq) →ₗ[Fq] Fq := LinearMap.proj 0
theorem up_down : up ∘ₗ down = LinearMap.id := LinearMap.ext fun _ => _root_.funext fun s => by rw [Subsingleton.elim s 0]; rfl
/-- The true lanes of shows, and the polynomials through two equal lists. -/
def vals (v : List (Show Fq)) : List (Fin 1 → Fq) := v.map fun s => up s.value
def consts (v : List (Fq × ℕ)) : List Fq[X] := polysOf 2 v.length fun _ => v.map (·.1)
theorem through_const (x : Fq) : throughPts (fun _ : Fin 2 => x) = C x :=
  eq_of_natDegree_lt_card_of_eval_eq _ _ (Deal.helper_inj (M := 2) (by omega)) (fun a => by rw [throughPts_eval (Deal.helper_inj (by omega)), eval_C]) (by
    have := throughPts_natDegree_le (Deal.helper_inj (M := 2) (by omega)) (d := 0) (v := fun _ => x) (by omega) ⟨C x, by simp, fun _ _ => eval_C⟩
    rw [Fintype.card_fin, natDegree_C]; omega)
theorem consts_get (v : List (Fq × ℕ)) {i} (h : i < v.length) (t : Fq) : ((consts v).getD i 0).eval t = v[i].1 := by
  rw [consts, polysOf, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range, through_const, eval_C,
    List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
theorem consts_length (v : List (Fq × ℕ)) : (consts v).length = v.length := by simp [consts, polysOf]
def spot : Tag → ℕ | .coin i => i | _ => 100
def lanesMsg (v : List (Show Fq)) : Bytes := wire ((vals v).flatMap ofFn)
def listMsg (v : List Fq) : Bytes := le 4 2 ++ (ofFn fun _ : Fin 2 => wire v).flatten
variable (γ : ℕ → Ext Fq)
/-- The inputs along the path. -/
def walk : Plan 1 Fq α → List (Input 1)
  | .deal _ _ k => .dealt :: walk k
  | .take k => .taken :: walk k
  | .echo k => .echoed :: walk k
  | .show v k => .shown (vals v) :: walk (k (vals v))
  | .list v k => .listed (consts v) :: walk (k (consts v))
  | .coin t k => .coin (γ (spot t)) :: walk (k (γ (spot t)))
  | _ => []
/-- The messages along the path. A take after an echo reads the same message. -/
def say : Bool → Plan 1 Fq α → List Bytes
  | _, .deal _ _ k => say false k
  | e, .take k => (if e then [] else [Pair.delivery]) ++ say false k
  | _, .echo k => Pair.delivery :: say true k
  | _, .show v k => lanesMsg v :: say false (k (vals v))
  | _, .list v k => listMsg (v.map (·.1)) :: say false (k (consts v))
  | _, .coin t k => say false (k (γ (spot t)))
  | _, _ => []
/-- Each coin on the path is off the nodes and outside the set for its view. -/
def Good (bad : List (Input 1) → Finset (Ext Fq)) : List (Input 1) → Plan 1 Fq α → Prop
  | V, .deal _ _ k => Good bad (V ++ [.dealt]) k
  | V, .take k => Good bad (V ++ [.taken]) k
  | V, .echo k => Good bad (V ++ [.echoed]) k
  | V, .show v k => Good bad (V ++ [.shown (vals v)]) (k (vals v))
  | V, .list v k => Good bad (V ++ [.listed (consts v)]) (k (consts v))
  | V, .coin t k => Off (γ (spot t)) ∧ γ (spot t) ∉ bad V ∧ Good bad (V ++ [.coin (γ (spot t))]) (k (γ (spot t)))
  | _, _ => True
/-- Coins come in rising order from `lo` on, shows are short, and at most `d` messages are left. -/
def Tidy : ℕ → ℕ → Plan 1 Fq α → Prop
  | lo, d, .deal _ _ k => Tidy lo d k
  | lo, d, .take k | lo, d, .echo k => 1 ≤ d ∧ Tidy lo (d - 1) k
  | lo, d, .show v k => 1 ≤ d ∧ v.length < 2 ^ 32 ∧ ∀ o, Tidy lo (d - 1) (k o)
  | lo, d, .list _ k => 1 ≤ d ∧ ∀ o, Tidy lo (d - 1) (k o)
  | lo, d, .coin t k => lo ≤ spot t ∧ (∀ i, t = .coin i → i < 100) ∧ ∀ r, Tidy (spot t + 1) d (k r)
  | _, _, _ => True
/-- True answers and coins off the nodes lead to a pass with `P`. -/
def Goes (P : α → Prop) : Plan 1 Fq α → Prop
  | .deal _ _ k | .take k | .echo k => Goes P k
  | .show v k => Goes P (k (vals v))
  | .list v k => Goes P (k (consts v))
  | .coin _ k => ∀ r, Off r → Goes P (k r)
  | .pass a => P a
  | .stop => False
  | .sealed .. => True
theorem goes_of {gl : α → β} {P : β → Prop} : ∀ c : Plan 1 Fq α, Clear P (c.map up gl) → Goes (P <| gl ·) c
  | .deal _ _ c, h => goes_of c (h.after (e := .dealt) trivial (by simp))
  | .take c, h => goes_of c (h.after (e := .taken) trivial (by simp))
  | .echo c, h => goes_of c (h.after (e := .echoed) trivial (by simp))
  | .coin _ c, h => fun r hr => goes_of (c r) (h.after (e := .coin r) trivial fun _ e => Input.coin.inj e ▸ hr)
  | .show v c, h => goes_of (c _) (by
    have := h.after (e := .shown (vals v)) (by
      show vals v = (v.map (Show.map up)).map Show.value
      rw [List.map_map]
      refine List.map_congr_left fun y _ => _root_.funext fun s => ?_
      simp [Show.value, Show.map, up, List.map_map, Function.comp_def]
      induction y.pairs with
      | nil => simp
      | cons a l ih => simp [ih]) (by simp)
    simpa [Plan.map, vals] using this)
  | .list v c, h => goes_of (c _) (by
    have := h.after (e := .listed (consts v)) ⟨by simp [consts_length], fun i hi s => by
      rw [List.length_map] at hi
      rw [consts_get v hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]; rfl⟩ (by simp)
    simpa [Plan.map, consts_length] using this)
  | .sealed .., _ => trivial
  | .pass a, h => (h [] (honest_nil _) (by simp [GoodCoins])).2 _ rfl
  | .stop, h => (h [] (honest_nil _) (by simp [GoodCoins])).1 trivial
theorem pick (bad : List (Input 1) → Finset (Ext Fq)) (hb : ∀ V, #(bad V) ≤ 2 ^ 25) : ∀ (c : Plan 1 Fq α) lo d V (γ₀ : ℕ → Ext Fq), Tidy lo d c →
    ∃ γ, (∀ i < lo, γ i = γ₀ i) ∧ Good γ bad V c
  | .deal _ _ k, _, _, _, γ₀, h => pick bad hb k _ _ _ γ₀ h
  | .take k, _, _, _, γ₀, h | .echo k, _, _, _, γ₀, h => pick bad hb k _ _ _ γ₀ h.2
  | .show _ k, _, _, _, γ₀, h => pick bad hb (k _) _ _ _ γ₀ (h.2.2 _)
  | .list _ k, _, _, _, γ₀, h => pick bad hb (k _) _ _ _ γ₀ (h.2 _)
  | .coin t k, lo, d, V, γ₀, h => by
    obtain ⟨r, hr⟩ := Pair.fresh (bad V ∪ (range 33).image fun j : ℕ => Ext.of (j : Fq))
      ((card_union_le _ _).trans (by have := hb V; have := (card_image_le (s := range 33) (f := fun j : ℕ => (Ext.of (j : Fq) : Ext Fq))); simp at this; omega))
    obtain ⟨γ, e, g⟩ := pick bad hb (k r) _ d (V ++ [.coin r]) (Function.update γ₀ (spot t) r) (h.2.2 r)
    have er : γ (spot t) = r := by rw [e _ (by omega), Function.update_self]
    refine ⟨γ, fun i hi => by rw [e i (by have := h.1; omega), Function.update_of_ne (by have := h.1; omega)], ?_⟩
    rw [Good, er]
    exact ⟨fun j hj e => hr (mem_union_right _ (mem_image.2 ⟨j, mem_range.2 (by omega), e.symm⟩)), fun m => hr (mem_union_left _ m), g⟩
  | .pass _, _, _, _, γ₀, _ | .stop, _, _, _, γ₀, _ | .sealed .., _, _, _, γ₀, _ => ⟨γ₀, fun _ _ => rfl, trivial⟩
theorem Good.coins {bad} : ∀ (c : Plan 1 Fq α) V, Good γ bad V c → ∀ U r, U ++ [.coin r] <+: walk γ c → r ∉ bad (V ++ U) := by
  have step {e : Input 1} {W V} (ih : ∀ U r, U ++ [.coin r] <+: W → r ∉ bad (V ++ [e] ++ U)) (he : ∀ r, e = .coin r → r ∉ bad V) :
      ∀ U r, U ++ [.coin r] <+: e :: W → r ∉ bad (V ++ U)
    | [], r, h => by rw [List.append_nil]; exact he r (List.cons_prefix_cons.1 h).1.symm
    | u :: U, r, h => by
      obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
      simpa using ih U r h'
  intro c
  induction c with
  | deal _ _ k ih | take k ih | echo k ih => exact fun V h => step (ih _ h) nofun
  | «show» v k ih | list v k ih => exact fun V h => step (ih _ _ h) nofun
  | coin t k ih => exact fun V h => step (ih _ _ h.2.2) fun r e => Input.coin.inj e ▸ h.2.1
  | _ => exact fun V _ U r h => by simp [walk] at h
theorem say_le : ∀ (c : Plan 1 Fq α) lo d e, Tidy lo d c → (say γ e c).length ≤ d
  | .deal _ _ k, _, _, _, h => say_le k _ _ _ h
  | .take k, _, _, e, h => by have := say_le k _ _ false h.2; have := h.1; cases e <;> simp [say] <;> omega
  | .echo k, _, _, _, h => by have := say_le k _ _ true h.2; have := h.1; simp [say]; omega
  | .show v k, _, _, _, h => by have := say_le (k (vals v)) _ _ false (h.2.2 _); have := h.1; simp [say]; omega
  | .list v k, _, _, _, h => by have := say_le (k (consts v)) _ _ false (h.2 _); have := h.1; simp [say]; omega
  | .coin t k, _, _, _, h => say_le (k _) _ _ false (h.2.2 _)
  | .pass _, _, _, _, _ | .stop, _, _, _, _ | .sealed .., _, _, _, _ => Nat.zero_le _

theorem Tidy.ite {P : Prop} [Decidable P] {c c' : Plan 1 Fq α} {lo d} (h : Tidy lo d c) (h' : Tidy lo d c') : Tidy lo d (if P then c else c') := by
  split_ifs <;> assumption
theorem tidy_folds {pub τ'} {last : ℕ → Ext Fq → Ext Fq → Ext Fq → Plan 1 Fq α} (hl : ∀ lo d i F G H, lo ≤ 100 → 3 ≤ d → Tidy lo d (last i F G H)) :
    ∀ fuel f i len u v z d, f + fuel ≤ 50 → 3 * fuel + 3 ≤ d → Tidy (f + 1) d (GyreHelped.Engine.foldsTo Pair.pair pub τ' last fuel f i len u v z)
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | fuel + 1, f, i, len, u, v, z, d, h1, h2 => by
    have short (K lo : ℕ) (F : ℕ → Fin 16 → Show Fq) (hK : K ≤ 16) :
        (((List.range' lo (2 * K + 1 - 2 * lo)).filter (· ≠ K)).flatMap fun c => ofFn (F c)).length < 2 ^ 32 := by
      have := List.length_filter_le (fun x => decide (x ≠ K)) (List.range' lo (2 * K + 1 - 2 * lo))
      simp only [List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range'] at this ⊢
      omega
    unfold GyreHelped.Engine.foldsTo
    split_ifs with c
    · exact ⟨by omega, short _ _ _ le_rfl, fun _ => ⟨by omega, by omega, fun _ => ⟨le_rfl, fun _ e => by cases e; omega, fun _ =>
        Tidy.ite trivial (tidy_folds hl fuel (f + 1) _ _ _ _ _ _ (by omega) (by omega))⟩⟩⟩
    · exact ⟨by omega, short _ _ _ (by omega), fun _ => ⟨by omega, by omega, fun _ => ⟨le_rfl, fun _ e => by cases e; omega, fun _ =>
        Tidy.ite trivial (hl _ _ _ _ _ _ (by show f + 1 + 1 ≤ _; omega) (by omega))⟩⟩⟩
theorem tidy_end {v : Ext Fq → _} {P : List Fq[X] → Prop} [DecidablePred P] (a : α) {lo d} (h1 : lo ≤ 100) (h2 : 3 ≤ d) :
    Tidy lo d (.echo <| .coin .degree fun δ => .list (v δ) fun ps => if P ps then .echo (.pass a) else .stop) :=
  ⟨by omega, h1, fun _ e => Tag.noConfusion e, fun _ => ⟨by omega, fun _ => Tidy.ite ⟨by omega, trivial⟩ trivial⟩⟩
theorem tidy_last {n τ τ'} (a : α) (lo d i F G H) (h1 : lo ≤ 100) (h2 : 3 ≤ d) : Tidy lo d (lastOpen Pair.pair n τ τ' i F G H (.pass a)) := by
  unfold lastOpen
  exact tidy_end (P := fun ps => ∀ s : Fin 1, (laneExt ps 0 s).mul (laneExt ps 16 s) = laneExt ps 32 s) a h1 h2
theorem tidy_open {r c v} {k : Ext Fq → Plan 1 Fq α} {d} (hd : 40 ≤ d) (hk : ∀ x, Tidy 1 (d - 1 - 1 - 1 - 1) (k x)) :
    Tidy 0 d (.deal r c <| .echo <| .take <| .echo <| .list v fun _ => .coin (.coin 0) k) :=
  ⟨by omega, by omega, by omega, by omega, fun _ => ⟨le_rfl, fun _ e => by cases e; omega, hk⟩⟩
theorem tidy_check {pub n τ τ' log} (a : α) {d} (hd : 40 ≤ d) : Tidy 0 d (check Pair.pair pub n τ τ' log (.pass a)) := by
  simp only [check_to]
  unfold checkTo coinPlan
  exact Tidy.ite trivial (tidy_open hd fun _ => tidy_folds (tidy_last a) 8 0 _ _ _ _ _ _ (by omega) (by omega))
/-- At most `r` rounds of short shows. -/
def Rounds : ℕ → Circ 1 Fq α → Prop
  | _, .ret _ => True
  | r, .ask v k => 1 ≤ r ∧ v.length < 2 ^ 32 ∧ ∀ o, Rounds (r - 1) (k o)
theorem tidy_circ {K : α → List (Show Fq × (Fin 1 → Fq)) → Plan 1 Fq β} (hK : ∀ a log d, 40 ≤ d → Tidy 0 d (K a log)) :
    ∀ (c : Circ 1 Fq α) r log d, Rounds r c → 40 + r ≤ d → Tidy 0 d (c.plan K log)
  | .ret a, _, log, d, _, h => hK a log d (by omega)
  | .ask _ k, r, _, d, h, h' => ⟨by omega, h.2.1, fun o => tidy_circ hK (k o) (r - 1) _ _ (h.2.2 o) (by have := h.1; omega)⟩
end Refine.GyreHelpedBatch.Witness.Crew
