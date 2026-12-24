import MoulinUnaided.Refused.Wide.Statement
import MoulinUnaided.Refused.Keyed.First.Proof
/-! # The counts do not read the cap on the hash of commitments -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Wide
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined Suite
open OneKey (Tools closed isWhole isSmall)
open EngineWire (compileParts naming)
open EngineWire.Join
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
open Keyed (screened)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {K₀ X β : Type} {κ : Capsule K₀} {σ : Slots}
theorem game_asks {A : Player Q T L n κ σ X (Forgery τ)} {k s m w p d : ℕ} (hA : Level.Wide A k s m w p) (ho : Opens A d) :
    Crossed.Asking (game ((board Q T L n).bearing.unanswered 4) A) (k + 39 * s + 5) (1280 * (s + m)) d := by
  have steps := upward_calls (A := A) (o := (· matches .step ..)) (o' := realMoves (τ := τ) (fun _ => false) true fun _ => false) (e := fun _ => false)
    (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
    fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id
  have oracles := read_counts (τ := τ) (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A) (o := Sum.isLeft) (b := fun _ => false)
    (a := 39) (u := 0) (l := 5) (k := k) (m := 0) (setup_free _)
    (last_callsBorn (c := fun _ => true) (fun _ => rfl) fun _ _ _ _ => Prog.Calls.bind (a := 1) (.call_one _) fun _ => .accepts (k := 1) (fun _ => .call_one _) ..)
    (heard_calls (a := 1) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y
      · exact (inner_calls (fun _ => rfl) (fetch_free ..)).map
      · trivial
      · trivial
      show Prog.Calls _ (ite _ _ _) _
      split_ifs with h; · trivial
      refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x u => ?_) (EngineWire.quiet_lines (e := outside) _ _ _ _ (fun _ _ => rfl)
        (fun _ _ => rfl) (y := y) (fun x e => h (by rw [e]; rfl)) _) _)
      rcases x with x | x
      swap; · exact ⟨le_rfl, fun _ => trivial⟩
      refine inner_calls (c := fun _ => true) (fun _ => rfl) ?_
      rcases x with ((_ | _ | _ | _) | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩
      any_goals trivial
      exacts [⟨le_rfl, fun _ => trivial⟩, .ite (fun _ => trivial) trivial, fun _ => trivial, .ite (fun _ => trivial) trivial])
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.oracles) steps
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
  have early := read_counts (τ := τ) (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A)
    (o := (· matches .inr (.inr _))) (b := Want.isMessage) (a := 0) (u := 1280) (l := 0) (k := 0) (setup_free _)
    (last_callsBorn (c := fun _ => false) (fun _ => rfl) fun _ _ _ _ => .none _ 0)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y
      · exact (inner_calls (c := fun _ => false) (fun _ => rfl) (.none _ _)).map
      · trivial
      · trivial
      refine .ite trivial (Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x u => ?_) (EngineWire.reads_lines _ _ _ _ y _) _).mono ?_))
      · rcases x with x | x
        exacts [inner_calls (c := fun _ => false) (fun _ => rfl) (.none _ _), ⟨le_rfl, fun _ => trivial⟩]
      · rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl)
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) steps
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.messages)
  have later := read_streams (τ := τ) (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A) (b := 2) (fun i k x c z => by
    rw [heard_step]
    exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (JoinedWhole.acts_joined i k x c z)) steps
  refine ⟨(Prog.Calls.via (k := 1) (fun y => ?_) oracles).mono (by simp), (Prog.Calls.via (k := 1) (fun y => ?_) (early.or later)).mono
    (le_of_eq (by show _ * (_ + (2 * 2 + 1) * 256 * s) = _; ring)), fun j => (Prog.Calls.via (k := 1) (fun y => ?_)
    (read_further (τ := τ) (board Q T L n) C _ (upward A) (upward_calls (o := fun _ => false)
      (fun x => (Prog.Calls.none _ 0)) (ho j)))).mono (one_mul d).le⟩
  all_goals rcases y with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
theorem opens_screened {A : Player Q T L n κ σ X (Forgery τ)} {d} (party : Fin σ.U → Fin Z.n) (h : Opens A d) : Opens (screened party A) d :=
  fun j x => ((Prog.Calls.serve (k := 1) (Keyed.screen_calls _) (h j x) _).mono (one_mul d).le).map
theorem wide_screened {A : Player Q T L n κ σ X (Forgery τ)} {k s m w p} (party : Fin σ.U → Fin Z.n) (b : Level.Wide A k s m w p) :
    Level.Wide (screened party A) k s m w p := (Keyed.counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2 b
section
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T) {A : Player Q T L n κ σ X (Forgery τ)} {k s m w p : ℕ}
attribute [local irreducible] Law.Calls compileParts plainly in
theorem reduction_counts (hA : Level.Wide A k s m w p) : Reduction party F₀ A k s m w := by
  have hS := apart_same_calls; have hM := engine_apart_moves
  have down {o : Asked Q T → Bool} {k} (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t)))
      (h : ∀ i, (lower party F₀ A i).Calls (Sum.elim o fun _ => false) k) (i) : (plainly party F₀ A i).Calls o k := by
    unfold plainly; exact hM _ _ _ _ T.wider _ o k ho h i
  have ms := down (fun _ _ _ _ _ _ => rfl) (Level.lower_messages (party := party) (F₀ := F₀) hS hA)
  obtain ⟨c, c'⟩ := Level.counted (party := party) (F₀ := F₀) hS hA hM
  refine ⟨c, c', fun x => ⟨by unfold compileParts; rfl, ?_, ?_⟩⟩
  · refine ((serve_both (whole_compiling L x.2) (toss_wired L (fun y => by rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> exact le_rfl)
      (down (fun _ _ _ _ _ _ => rfl) (Level.lower_whole hS hA)) _) (toss_wired L (fun y => by
        rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _) ms _) _).of_le fun y => ?_).mono
      (b := w + 2 * m) (by omega)
    rcases y with _ | y; exacts [id, by cases y <;> exact id]
  · refine ((Prog.Calls.serve (coin_compiling L x.2) (toss_wired L (fun y => by
      rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ <;> first | exact le_rfl | exact Nat.zero_le _) ms _) _).of_le fun y => ?_).mono (one_mul m).le
    rcases y with y | _; exacts [by cases y <;> exact id, id]
theorem solver_counts {d} (hA : Level.Wide A k s m w p) (ho : Opens A d) : Solvers party F₀ Ψ A k s m d :=
  have c := crossed_solvers _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) _ _ _ (game_asks hA ho)
  ⟨c, (c.clash _).map⟩
end
attribute [local irreducible] Reduction Solvers in
theorem counted : Counted := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p b B hB => by
  rcases List.mem_pair.1 hB with rfl | rfl
  · exact ⟨reduction_counts party F₀ b, fun d h => solver_counts party F₀ Ψ b h⟩
  · exact ⟨reduction_counts party F₀ (wide_screened party b), fun d h => solver_counts party F₀ Ψ (wide_screened party b) (opens_screened party h)⟩
open KeysFirst in
attribute [local irreducible] Active.game Law.Calls compileParts plainlyAt joint screened in
theorem countedFirst : CountedFirst := by
  intro Q Z C R L n K₀ X X' κ σ _ _ _ T party tag F₀ Ψ A x₀ k s m w p d b o B
  have b' (e) : Level.Wide (B e) k s m w p := wide_screened party (b e)
  have asks (e) := game_asks (b' e) (opens_screened party (o e))
  obtain ⟨c, c'⟩ := KeysFirst.Keyed.counted (party := party) (tag := tag) (F₀ := F₀) b'
  have a := (keys_first_counts _ _ _ _ _ _ _ _ κ σ (plans T) tag party F₀ Ψ.prf (fun e => Active.flat (T e)) (KeysFirst.Refused.games B) (.random Oracle.law)).1 _ _ _ asks
  have g := crossed_solvers _ _ _ _ _ _ _ (plans T).all κ σ party F₀ Ψ.prf (fun x => Active.flat (T x.1) x.2) _ (.random Oracle.law) _ _ _ a
  exact ⟨c, c', g, (g.clash _).map,
    fun t u => in_use_counts _ _ _ _ _ _ _ (plans T).all κ σ party F₀ Ψ.prf _ _ (.random Oracle.law) t _ _ u a.oracles a.streams,
    fun W G enc => written_counts _ _ _ _ _ _ _ (plans T).all κ σ party F₀ Ψ.prf _ _ (.random Oracle.law) W G enc _ _ _ a, asks⟩
theorem hashing_none {o} (f) (h : ∀ a j r, o (.inl (.ideal none (.inr (.G a j r)))) = false) (c x) :
    (hashing (Q := Q) (T := T) (L := L) (n := n) (κ := κ) (σ := σ) (X := X) f c x).Calls o 0 := by
  induction c with
  | zero => trivial
  | succ c ih => exact ⟨by rw [h]; exact le_rfl, fun _ => by rw [Nat.zero_sub]; exact ih⟩
theorem hashing_calls {o} (f) (h : ∀ a j r, o (.inl (.ideal none (.inr (.G a j r)))) = true) (c x j) :
    (hashing (Q := Q) (T := T) (L := L) (n := n) (κ := κ) (σ := σ) (X := X) f c x).Calls o j ↔ c ≤ j := by
  induction c generalizing j with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
  | succ c ih =>
    unfold hashing Prog.Calls
    rw [h, Bool.toNat_true]
    exact ⟨fun u => by have := (ih _).1 (u.2 none); have := u.1; omega, fun u => ⟨by omega, fun _ => (ih _).2 (by omega)⟩⟩
theorem beyond : Beyond := fun Q Z C R T L n K₀ X κ σ f c lo hi =>
  ⟨⟨hashing_none f (fun _ _ _ => rfl) c, fun x => hashing_none f (fun _ _ _ => rfl) c x, fun x => (hashing_calls f (fun _ _ _ => rfl) c x _).2 hi, hashing_none f (fun _ _ _ => rfl) c,
    hashing_none f (fun _ _ _ => rfl) c, hashing_none f (fun _ _ _ => rfl) c, Nat.zero_le _, Nat.zero_le _⟩,
    fun _ => hashing_none f (fun _ _ _ => rfl) c, fun _ _ _ _ _ _ b => absurd ((hashing_calls f (fun _ _ _ => rfl) c ((), fun _ => none) _).1 (b.hashes _)) (not_le.2 lo)⟩

section
variable {K : ℕ}
theorem parties {ρ} (h : ρ < K) : ((seats K).com ρ).parties = Finset.Ico (25 * ρ) (25 * ρ + 25) := by
  show (Finset.univ.filter fun j : Fin (25 * K) => j.val / 25 = ρ).image Fin.val = Finset.Ico (25 * ρ) (25 * ρ + 25)
  ext i
  rw [Finset.mem_Ico]
  refine Finset.mem_image.trans ⟨fun ⟨j, a, b⟩ => ?_, fun a => ⟨⟨i, show i < 25 * K by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, show i / 25 = ρ by omega⟩, rfl⟩⟩
  have a : j.val / 25 = ρ := (Finset.mem_filter.1 a).2
  have b : j.val = i := b
  omega
theorem corrupt {ρ} (h : ρ < K) : (((seats K).com ρ).parties.filter (· ∈ taken K)).card = 16 := by
  have : ((seats K).com ρ).parties.filter (· ∈ taken K) = Finset.Ico (25 * ρ + 9) (25 * ρ + 25) := by
    rw [parties h]; ext i
    simp only [taken, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega
theorem seats_ok : (seats K).Ok (taken K) := by
  refine ⟨fun i j _ h => h, fun ρ => ?_⟩
  by_cases h : ρ < K
  · have a : ((seats K).com ρ).parties.card = 25 := by rw [parties h, Nat.card_Ico]; omega
    refine .inl ⟨show 2 ≤ 17 by decide, a ▸ show 17 ≤ 25 by decide, a ▸ by decide, lt_of_eq_of_lt ?_ (show 16 < 17 by decide)⟩
    convert corrupt h
  · refine .inr ⟨Finset.image_eq_empty.2 (Finset.filter_eq_empty_iff.2 fun j _ e => ?_), show 2 ≤ 17 by decide, show 17 ≤ 128 by decide⟩
    have : j.val < 25 * K := j.2
    have e : j.val / 25 = ρ := e
    omega
theorem hosts_injective : Injective (hosts K) := fun u v e => by
  have e : 25 * (u.val / 9) + u.val % 9 = 25 * (v.val / 9) + v.val % 9 := congrArg Fin.val e
  exact Fin.ext (by omega)
theorem hosts_range (j : Fin (25 * K)) : j.val ∉ taken K ↔ j ∈ Set.range (hosts K) := by
  have := j.2
  simp only [taken, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => ⟨⟨9 * (j / 25) + j % 25, by omega⟩, Fin.ext ?_⟩, fun ⟨u, e⟩ h => ?_⟩
  · show 25 * ((9 * (j.val / 25) + j.val % 25) / 9) + (9 * (j.val / 25) + j.val % 25) % 9 = j.val
    omega
  · have e : 25 * (u.val / 9) + u.val % 9 = j.val := congrArg Fin.val e
    omega
theorem slots_each (u : Fin (slots K).U) : (Finset.univ.filter ((slots K).host · = u)).card = 128 := by
  have : u.val < 9 * K := u.2
  rw [← Finset.card_image_of_injective _ Fin.val_injective, show Finset.image Fin.val _ = Finset.Ico (128 * u.val) (128 * u.val + 128) from ?_, Nat.card_Ico]
  · omega
  ext i
  rw [Finset.mem_Ico]
  refine Finset.mem_image.trans ⟨fun ⟨j, a, b⟩ => ?_, fun a => ⟨⟨i, show i < 9 * K * 128 by omega⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext (show i / 128 = u.val by omega)⟩, rfl⟩⟩
  have a : j.val / 128 = u.val := congrArg Fin.val (Finset.mem_filter.1 a).2
  omega
end
theorem line : Line := by
  unfold Line
  intro K Q runs
  obtain ⟨-, -, -, -, -, r, -, r₁, r₂, r₃, -⟩ := Level.met
  have a : OneKey.AtCaps Q (seats K) ⟨0, 2 ^ 22⟩ (2 ^ 62 + 2 ^ 55) 0 (2 ^ 72) (2 ^ 72) 0 :=
    ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le _, le_rfl, by norm_num, le_rfl, show 25 * 2 ^ 22 ≤ 2 ^ 29 by norm_num⟩
  have b : (slots K).n ≤ 2 ^ 38 := show 9 * 2 ^ 22 * 128 ≤ 2 ^ 38 by norm_num
  clear_value K
  exact ⟨seats_ok, fun _ h => ⟨parties h, corrupt h⟩, hosts_injective, hosts_range, a, b, slots_each, by decide, r, r₁, r₂, r₃⟩
end MoulinUnaided.Active.Wide
