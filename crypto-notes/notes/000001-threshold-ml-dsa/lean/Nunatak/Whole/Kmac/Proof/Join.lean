import Nunatak.Whole.Kmac.Proof.Top
import Nunatak.Whole.Kmac.Proof.Keys
import Nunatak.Engine.Keygen.Proof.Coupling.Counts
import Common.Channels.Proof.Prf
/-! # Keys and queries of the solvers against KMAC, and the bounds on forgeries -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Finset Function Common Common.Channels Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Couple (partyLeft runLeft)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {L : ℕ} {H : Type} (d : (Fin 11 → Fq) ≃ G.E)

/-! ## The bytes -/
theorem places (x : Name) (u : Places L x) : (addressAt x u).2 < max 772224 L := by
  have a : ∀ l : Labels.Label, l.len ≤ 772224 := by decide +kernel
  have b : ∀ l : Label, l.len ≤ 772224 := by decide +kernel
  rcases x with s | s
  · rcases u with u | ⟨i, j, t⟩
    exacts [lt_max_of_lt_left (u.2.2.isLt.trans_le (a _)), lt_max_of_lt_right t.isLt]
  · exact lt_max_of_lt_left (u.2.2.isLt.trans_le (b _))
theorem exact : Exact := fun _ _ d => ⟨address_inj, places, fun K k x h => readAt_design d K k x h⟩
theorem card_run : Fintype.card Place = 270656 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  decide +kernel
theorem card_batch : Fintype.card (Labels.Place ⊕ Signer × Fin 1025 × Fin L) = 5123456 + 2050 * L := by
  have : Fintype.card Labels.Place = 5123456 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    decide +kernel
  rw [Fintype.card_sum, this]
  simp [Fintype.card_prod]; ring

/-! ## Keys -/
theorem oneKey_eq (K : PairKey → Bytes × ℕ → Fin 256) {n : ℕ}
    {S : Bool → Prog (Empty ⊕ H × Bytes × ℕ) (Two (fun _ => Unit) fun _ => Fin 256) Prop} (h : ∀ sign, Handles n (S sign) ∅) :
    max (prfMany Env.closed K (S true)) (prfMany Env.closed K (S false)) = oneKey K n S := by
  rw [manyKeys _ _ _ _ _ _ Env.closed K _ n (h true), manyKeys _ _ _ _ _ _ Env.closed K _ n (h false)]; rfl
theorem handles_toKmac {n : ℕ} {D : Prog (Empty ⊕ H × Name) (Two (fun _ => Unit) fun _ => Raw L × KRec G) Prop}
    (h : Spans handle n D ∅) (sign : Bool) : Handles n (toKmac d sign D) ∅ := by
  refine Spans.handles (s := ∅) (Spans.map (h.serve (fun x past => ?_) le_rfl _) _) (by simp)
  rcases x with e | ⟨h, x⟩
  · exact e.elim
  · simp only [answer]
    refine Only.map (Only.each fun j => ?_) _
    exact Only.call _ fun _ e => e
theorem keys : Keys := fun G κ L d K prf c expandA A n hA => by
  have hA' : A.Calls Hybrids.isStart n := hA.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)
  intro D D'
  have a := handles_toKmac (D := D) d (spans_shared prf c expandA hA')
  have b := handles_toKmac (D := D') d (spans_pair prf c expandA hA')
  exact ⟨fun s => ⟨a s, b s⟩, oneKey_eq K (S := (toKmac d · D)) a, oneKey_eq K (S := (toKmac d · D')) b⟩

/-! ## Queries -/
theorem left_after {Yb : Type} (c : Party) (w : ℕ) {r r' : Keygen.Run G κ Yb} {i : Party} (h : ¬ (i = c ∨ (r.party i).done))
    (e : r'.party = r.party) {o : Option (Outbox G κ × PState G κ)} (ho : ∀ a, o = some a → Sound.Frame (r.party i) a.2) (s : ℕ) :
    w + runLeft c (fun _ => w) (r'.after i s o) ≤ runLeft c (fun _ => w) r := by
  simp only [PState.done, not_or, not_le] at h
  have hi : i ∈ univ.erase c := by simp [h.1]
  have key : ∀ st', w + partyLeft (fun _ => w) st' ≤ partyLeft (fun _ => w) (r.party i) →
      w + ∑ j ∈ univ.erase c, partyLeft (fun _ => w) (update r.party i st' j) ≤ runLeft c (fun _ => w) r := fun st' e => by
    rw [runLeft, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, update_self,
      sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
    omega
  have e₁ : partyLeft (fun _ => w) (r.party i) = w + ∑ _ ∈ Ico ((r.party i).stage + 1) 10, w := by
    rw [partyLeft, if_neg h.2.1, sum_eq_sum_Ico_succ_bot h.2.2]
  unfold runLeft
  rcases o with _ | ⟨out, st'⟩ <;> simp only [Keygen.Run.after, e]
  · exact key _ (by rw [e₁]; simp [partyLeft, PState.stop])
  · have n := ho _ rfl
    exact key _ (by rw [e₁, partyLeft, n.1.2.2.2, if_neg h.2.1, n.2.1])
theorem leaves_step {Yb X : Type} {RX : X → Type} [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c expandA)
    (m : Mode G κ Yb X RX) (r i ib) : Leaves (fun z => z.2.party = r.party ∧ ∀ a, z.1 = some a → Sound.Frame (r.party i) a.2)
      (runStep F c expandA m r i (fun _ => none) ib) :=
  leaves_map _ (leaves_mono (Keygen.Wire.leaves_ev _ _ _) fun o v => ⟨rfl, fun a ha =>
    Sound.post_step _ _ _ _ _ a (by rw [Sound.Ok, ← ha]; exact v)⟩)
/-- The solver asks for the bytes of each record that it is asked for. -/
theorem toKmac_calls {D : Prog (Empty ⊕ H × Name) (Two (fun _ => Unit) fun _ => Raw L × KRec G) Prop} {a b : ℕ}
    (ha : D.Calls atRun a) (hb : D.Calls (!atRun ·) b) (sign : Bool) :
    (toKmac d sign D).Calls Sum.isRight (270656 * a + (5123456 + 2050 * L) * b) := by
  have one (h : H) (x : Name) (past : Prop) : (answer (O := Empty) (RO := fun _ => Unit) (L := L) d (.inr (h, x)) past).Calls
      Sum.isRight (Fintype.card (Places L x)) := by
    simp only [answer]
    refine .map (Prog.Calls.mono (Prog.Calls.each (a := 1) fun j => ?_) (mul_one _).le)
    exact .call_one _
  have c₁ (s) : Fintype.card (Places L (.inl s)) = 5123456 + 2050 * L := (Fintype.card_congr (Equiv.refl _)).trans card_batch
  have c₂ (s) : Fintype.card (Places L (.inr s)) = 270656 := (Fintype.card_congr (Equiv.refl _)).trans card_run
  generalize 270656 = u at *
  generalize 5123456 + 2050 * L = v at *
  unfold toKmac
  refine .map (Prog.Calls.serve_two (fun x past => ?_) ha hb _)
  rcases x with e | ⟨h, s | s⟩
  · exact e.elim
  · rw [if_neg (by simp [atRun]), ← c₁ s]; with_reducible exact one h (.inl s) past
  · rw [if_pos (by simp [atRun]), ← c₂ s]; with_reducible exact one h (.inr s) past
variable (prf : PairKey → Name → Raw L × KRec G) (c : Party) (expandA : Rho → Mat)
  {mode : ℕ → Mode G κ (Raw L) (H × Name) fun _ => Raw L × KRec G}
  (hm : ∀ k, (mode k).kem = .uniform ∧ Plain (mode k).pair ∧ Plain (mode k).vals) {A : KeyProg G κ (Raw L) Prop} {n : ℕ}
include hm
theorem solver_runs (hn : A.Calls (fun x => x matches .inr (.start _)) n) :
    (aside Keygen.Call.law ((playWith prf c expandA mode A).via swap)).Calls atRun (500 * (20 * n)) := by
  refine aside_calls _ ?_
  rw [playWith, via_map, via_serve]
  refine .map ((Couple.calls_serve (Inv := fun _ => True) (pot := fun s => (s.map (runLeft c fun _ => 500)).sum) ?_
    (Couple.spent_two 10000 0 hn hn) (s := []) trivial).mono (by simp; omega))
  intro x s _
  have ok := (host_mask prf c expandA hm x s).2
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact ⟨0, Nat.zero_le _, ok, fun _ => ⟨trivial, by simp⟩⟩
  · refine ⟨0, Nat.zero_le _, ok, leaves_via ?_ _⟩
    exact leaves_bind (Couple.leaves_draw c (fun _ => 500) roles) fun r e => ⟨trivial, by simp [e]⟩
  · revert ok
    simp only [Keygen.host]
    split
    · exact fun _ => ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    rename_i r hr
    split_ifs with h
    · exact fun _ => ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    have l := Couple.le_sum_map (runLeft c fun _ => 500) hr
    refine fun ok => ⟨500, ?_, ok, leaves_via ?_ _⟩
    · have := left_after c 500 h rfl (o := none) nofun 0
      omega
    · refine leaves_bind (leaves_step prf c expandA (mode k) r i _) fun y hy => ⟨trivial, ?_⟩
      have := left_after c 500 h hy.1 hy.2 (r.party i).stage
      have := Couple.sum_map_set (runLeft c fun _ => 500) hr (y.2.after i (r.party i).stage y.1)
      dsimp only; omega
  · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
  · refine ⟨0, Nat.zero_le _, ok, leaves_via ?_ _⟩
    simp only [Keygen.host]
    split
    · exact ⟨trivial, by simp⟩
    rename_i r hr
    split_ifs
    · exact ⟨trivial, by simp⟩
    · refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun v _ => ⟨trivial, ?_⟩
      have := Couple.sum_map_set (runLeft c fun _ => 500) hr { r with tables := v.2 }
      have e : runLeft c (fun _ => 500) { r with tables := v.2 } = runLeft c (fun _ => 500) r := rfl
      dsimp only; omega
    · exact ⟨trivial, by simp⟩
  · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
theorem answer_batch (k r i x T) :
    ((Keygen.answer prf c (mode k) r i x T).via swap).Calls (Sum.elim (!atRun ·) fun _ => false) (0 * (false : Bool).toNat) := by
  obtain ⟨h1, h2, h3⟩ := hm k
  cases x
  case oracle x => exact ⟨le_rfl, fun _ => trivial⟩
  case decaps j ct => simp only [Keygen.answer, h1]; split <;> trivial
  case derive p ss s =>
    simp only [Keygen.answer]
    split
    swap; · trivial
    rcases h2 with e | e | ⟨f, e⟩ <;> rw [e]
    · trivial
    · simp only [pairRec, via_map, lookup_via]
      exact (lookup_calls ..).map.map
    · exact ⟨le_rfl, fun _ => trivial⟩
  case seed p k' s =>
    simp only [Keygen.answer]
    split
    swap; · trivial
    rcases h3 with e | e | ⟨f, e⟩ <;> rw [e]
    · trivial
    · simp only [valsRec, via_map, lookup_via]
      exact (lookup_calls ..).map.map
    · exact ⟨le_rfl, fun _ => trivial⟩
  all_goals trivial
theorem solver_reads {w : ℕ} (hw : w = 1 ∨ ∀ k, (mode k).vals = .byF) (hr : A.Calls (fun x => x matches .inr (.batch ..)) n) :
    (aside Keygen.Call.law ((playWith prf c expandA mode A).via swap)).Calls (!atRun ·) (w * n) := by
  refine aside_calls _ ?_
  rw [playWith, via_map, via_serve]
  refine .map (hr.serve (fun x s => ?_) _)
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact fun _ _ _ => trivial
  · simp only [Keygen.host]
    split
    · trivial
    split
    · trivial
    simp only [runStep, via_bind, via_map, via_serve, via_pure]
    exact Prog.Calls.bind_le (a := 0 * 0) (b := 0) (Prog.Calls.map ((Prog.Calls.none _ 0).serve (answer_batch prf c hm k _ i) _))
      (fun _ => trivial) (Nat.zero_le _)
  · trivial
  · simp only [Keygen.host]
    split
    · trivial
    split
    · trivial
    split
    swap; · trivial
    rcases hw with rfl | e
    swap; · rw [e]; trivial
    rcases (hm k).2.2 with e | e | ⟨f, e⟩ <;> rw [e]
    · trivial
    · simp only [valsRec, via_bind, via_map, via_pure, lookup_via]
      exact Prog.Calls.bind_le (a := 0) (b := 0) (lookup_calls ..).map (fun _ => trivial) (Nat.zero_le _)
    · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
omit hm
theorem shared_runs (hn : A.Calls (fun x => x matches .inr (.start _)) n) : (toPrfShared prf c expandA A).Calls atRun (500 * (20 * n)) := by
  rw [shared_eq]; exact solver_runs prf c expandA (fun k => ⟨rfl, .inr (.inr ⟨fun _ => k, rfl⟩), .inl rfl⟩) hn
theorem pair_runs (hn : A.Calls (fun x => x matches .inr (.start _)) n) : (toPrfPair prf c expandA A).Calls atRun (500 * (20 * n)) := by
  rw [pair_eq]; exact solver_runs prf c expandA (fun k => ⟨rfl, .inr (.inl rfl), .inr (.inr ⟨fun s => (k, s), rfl⟩)⟩) hn
theorem queries : Queries := fun G κ L d prf c expandA A n r sign hn hr => by
  refine ⟨(toKmac_calls d (shared_runs prf c expandA hn) (b := 0 * r) ?_ sign).mono (by omega),
    (toKmac_calls d (pair_runs prf c expandA hn) (b := 1 * r) ?_ sign).mono (by rw [one_mul]; omega)⟩
  · rw [shared_eq]; exact solver_reads prf c expandA (fun k => ⟨rfl, .inr (.inr ⟨fun _ => k, rfl⟩), .inl rfl⟩) (.inr fun _ => rfl) hr
  · rw [pair_eq]
    exact solver_reads prf c expandA (fun k => ⟨rfl, .inr (.inl rfl), .inr (.inr ⟨fun s => (k, s), rfl⟩)⟩) (.inl rfl) hr
theorem perRun : PerRun := fun G κ L d K c expandA A n hA => by
  intro prf D D'
  obtain ⟨-, a, b⟩ := keys G κ L d K prf c expandA A n hA
  have a' := term_le d K (blind G κ L prf c expandA A).1 (shared_runs prf c expandA hA)
  have b' := term_le d K (blind G κ L prf c expandA A).2 (pair_runs prf c expandA hA)
  rw [a] at a'; rw [b] at b'
  push_cast at a' b'
  exact ⟨a', b'⟩

/-! ## Forgeries -/
theorem loss_le (K : PairKey → Bytes × ℕ → Fin 256) (n q : ℕ) (hA : A.Calls (fun x => x matches .inr (.start _)) 1) :
    keygenLoss c (joint L K (design d K)) expandA A n q ≤ kmacLoss d K c expandA A n q := by
  obtain ⟨h1, h2⟩ := perRun G κ L d K c expandA A 1 hA
  have : (20 : ℝ) / 2 ^ 306 = 20 * (1 : ℕ) / 2 ^ 307 + 20 * (1 : ℕ) / 2 ^ 307 := by
    rw [show (2 : ℝ) ^ 307 = 2 ^ 306 * 2 from pow_succ _ _]; generalize (2 : ℝ) ^ 306 = x; push_cast; ring
  simp only [keygenLoss, kmacLoss]
  linarith
theorem unforgeable_of (u : Whole.Unforgeable) : Unforgeable := by
  intro K _ H expandA G κ F M e e' L C ι c B J d q m r N P b hG hB hc hw hN hP W Fw prf B' w
  exact (u H expandA G κ F M e e' L C K (design ι K) c B J d q m r N P b hG hB hc hw hN hP).trans (Finset.sum_le_sum fun j _ =>
    add_le_add le_rfl (loss_le ι c expandA K d q ((oneRun_calls c e e' Fw H expandA C prf false j B hB).1.of_le
      (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))))
theorem strongUnforgeable_of (u : Whole.StrongUnforgeable) : StrongUnforgeable := by
  intro K _ H expandA G κ F M e e' L C ι c B J d q m r N P b hG hB hc hw hN hP W Fw prf B' w
  exact (u H expandA G κ F M e e' L C K (design ι K) c B J d q m r N P b hG hB hc hw hN hP).trans (Finset.sum_le_sum fun j _ =>
    add_le_add le_rfl (loss_le ι c expandA K d q ((oneRun_calls c e e' Fw H expandA C prf true j B hB).1.of_le
      (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))))
end Nunatak.Whole.Kmac
