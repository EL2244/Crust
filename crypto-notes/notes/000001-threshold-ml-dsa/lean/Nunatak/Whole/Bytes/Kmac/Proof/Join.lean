import Nunatak.Whole.Bytes.Kmac.Proof.Top
import Nunatak.Whole.Bytes.Kmac.Proof.Keys
import Nunatak.Whole.Bytes.Proof.Tags
import Nunatak.Whole.Kmac.Proof.Join
/-! # Keys and queries of the solvers against KMAC on the byte game, and the bounds on forgeries -/
noncomputable section
namespace Nunatak.Whole.Bytes.Kmac
open Classical Finset Function Common Common.Channels Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Couple (runLeft)
open Nunatak.Whole.Kmac (atRun Only Spans handle oneKey oneKey_eq)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {L L' : ℕ} {H : Type} (ι : (Fin 11 → Fq) ≃ G.E)

/-! ## The bytes -/
theorem places (x : Name) (u : Places L L' x) : (addressAt x u).2 < max 772224 (max L L') := by
  have old (x) (u : Whole.Kmac.Places L x) : (Whole.Kmac.addressAt x u).2 < max 772224 (max L L') :=
    (Whole.Kmac.places x u).trans_le (max_le_max le_rfl (le_max_left ..))
  rcases x with s | s
  · exact old (.inl s) u
  · rcases u with u | ⟨p, t | t⟩
    exacts [old (.inr s) u, lt_max_of_lt_left (t.isLt.trans (by norm_num)), lt_max_of_lt_right (lt_max_of_lt_right t.isLt)]
theorem exact : Exact := fun _ _ _ ι => ⟨address_inj, places, fun K k x h => readAt_design ι K k x h⟩
theorem card_run : Fintype.card (Whole.Kmac.Place ⊕ Keygen.Wire.Place × (Fin 32 ⊕ Fin L')) = 270656 + 864 + 27 * L' := by
  rw [Fintype.card_sum, Whole.Kmac.card_run]
  simp [Fintype.card_prod]; ring

/-! ## Keys -/
theorem handles_toKmac {n : ℕ} {S : Prog (Empty ⊕ H × Name) (Two (fun _ => Unit) fun _ => Rec G L L') Prop}
    (h : Spans handle n S ∅) (sign : Bool) : Handles n (toKmac ι sign S) ∅ := by
  refine Spans.handles (s := ∅) (Spans.map (h.serve (fun x past => ?_) le_rfl _) _) (by simp)
  rcases x with e | ⟨h, x⟩
  · exact e.elim
  · simp only [answer]
    refine Only.map (Only.each fun j => ?_) _
    exact Only.call _ fun _ e => e
theorem keys : Keys := fun G κ L L' ι D nm Mac K prf c expandA A n hA => by
  have hA' : A.Calls starts n := hA.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)
  intro S S'
  have a := handles_toKmac (S := S) ι (spans_shared D nm Mac prf c expandA hA')
  have b := handles_toKmac (S := S') ι (spans_pair D nm Mac prf c expandA hA')
  exact ⟨fun s => ⟨a s, b s⟩, oneKey_eq K (S := (toKmac ι · S)) a, oneKey_eq K (S := (toKmac ι · S')) b⟩
theorem handles_of_calls {X Y : Type} {p : Prog (Empty ⊕ H × X) (Two (fun _ => Unit) fun _ => Y) Prop} {m n : ℕ}
    (h : p.Calls Sum.isRight m) {T : Finset H} (l : T.card + m ≤ n) : Handles n p T := by
  induction p generalizing m T with
  | ret a => trivial
  | draw l' k ih => exact fun b => ih b (h b) l
  | ask x k ih =>
    rcases x with e | y
    · exact e.elim
    have a : 1 ≤ m := h.1
    have b := Finset.card_insert_le y.1 T
    exact ⟨by omega, fun r => ih r (h.2 r) (by show _ + (m - 1) ≤ n; omega)⟩

/-! ## Queries -/
theorem toKmac_calls {S : Prog (Empty ⊕ H × Name) (Two (fun _ => Unit) fun _ => Rec G L L') Prop} {a b : ℕ}
    (ha : S.Calls atRun a) (hb : S.Calls (!atRun ·) b) (sign : Bool) :
    (toKmac ι sign S).Calls Sum.isRight ((270656 + 864 + 27 * L') * a + (5123456 + 2050 * L) * b) := by
  have one (h : H) (x : Name) (past : Prop) : (answer (O := Empty) (RO := fun _ => Unit) (L := L) (L' := L') ι (.inr (h, x)) past).Calls
      Sum.isRight (Fintype.card (Places L L' x)) := by
    simp only [answer]
    refine .map (Prog.Calls.mono (Prog.Calls.each (a := 1) fun j => ?_) (mul_one _).le)
    exact .call_one _
  have c₁ (s) : Fintype.card (Places L L' (.inl s)) = 5123456 + 2050 * L :=
    (Fintype.card_congr (Equiv.refl _)).trans Whole.Kmac.card_batch
  have c₂ (s) : Fintype.card (Places L L' (.inr s)) = 270656 + 864 + 27 * L' := (Fintype.card_congr (Equiv.refl _)).trans card_run
  generalize 270656 + 864 + 27 * L' = u at *
  generalize 5123456 + 2050 * L = v at *
  unfold toKmac
  refine .map (Prog.Calls.serve_two (fun x past => ?_) ha hb _)
  rcases x with e | ⟨h, s | s⟩
  · exact e.elim
  · rw [if_neg (by simp [atRun]), ← c₁ s]; with_reducible exact one h (.inl s) past
  · rw [if_pos (by simp [atRun]), ← c₂ s]; with_reducible exact one h (.inr s) past
variable (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Name → Both L L' × KRec G) (c : Party) (expandA : Rho → Mat)
theorem leaves_deliver (m : Mode G κ (Both L L') (H × Name) fun _ => Rec G L L') (r : Keygen.Run G κ (Both L L')) {i : Party}
    (h : ¬ (i = c ∨ (r.party i).done)) (bad honest xs) : Leaves (fun y => 1000 + runLeft c (fun _ => 1000) y.2 ≤ runLeft c (fun _ => 1000) r)
      (Keygen.Wire.deliver D nm Mac prf c expandA m .byRecord r i bad honest xs) := by
  have step (r' : Keygen.Run G κ (Both L L')) (e : r'.party = r.party) (ib : Option (Outbox G κ)) :
      Leaves (fun z => z.2.party = r.party ∧ ∀ a, z.1 = some a → Sound.Frame (r.party i) a.2)
        (ib.elim (pure (none, r')) (runStep prf c expandA m r' i fun _ => none)) := by
    rcases ib with _ | ib
    · exact ⟨e, nofun⟩
    · exact e ▸ Whole.Kmac.leaves_step prf c expandA m r' i ib
  refine leaves_bind (leaves_receive D nm Mac prf c bad honest xs) fun ⟨ib, r'⟩ e => leaves_bind (step r' e ib) fun ⟨o, r''⟩ z => ?_
  have l := Whole.Kmac.left_after c 1000 h z.1 z.2 (r.party i).stage
  rcases o with _ | x
  · exact l
  · exact leaves_map _ (leaves_bind (any_leaves _) fun _ _ => leaves_bind (any_leaves _) fun _ _ => l)
/-- The program makes no call at the name of a batch. -/
def Off {α : Type} (p : GProg G κ (H × Name) (fun _ => Rec G L L') α) : Prop :=
  p.Calls (fun | .inl _ => false | .inr y => y.2.isLeft) 0
section Off
variable {m : Mode G κ (Both L L') (H × Name) fun _ => Rec G L L'} (hm : m.kem = .uniform ∧ Plain m.pair ∧ Plain m.vals)
theorem Off.serve {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → GProg G κ (H × Name) (fun _ => Rec G L L') (R x × σ)}
    (hh : ∀ x s, Off (h x s)) (q : Prog Q R α) (s : σ) : Off (q.serve h s) := (Prog.Calls.none q 0).serve (k := 0) hh s
theorem Off.lookup {N : Type} (T : N → Option (Rec G L L')) (x : N) :
    Off (lookupRec T x : GProg G κ (H × Name) (fun _ => Rec G L L') _) := by
  unfold lookupRec; split
  exacts [trivial, fun _ => trivial]
include hm
theorem vals_off (k s x T) : Off (valsRec prf m.vals k s (.inr x) T) := by
  rcases hm.2.2 with e | e | ⟨f, e⟩ <;> rw [e]
  exacts [trivial, Prog.Calls.map (Off.lookup ..), ⟨le_rfl, fun _ => trivial⟩]
theorem answer_off (r i x T) : Off (Keygen.answer prf c m r i x T) := by
  cases x
  case oracle x => exact ⟨le_rfl, fun _ => trivial⟩
  case decaps j ct => simp only [Keygen.answer, hm.1]; split <;> exact trivial
  case derive p ss s =>
    simp only [Keygen.answer]
    split
    swap; · exact trivial
    rcases hm.2.1 with e | e | ⟨f, e⟩ <;> rw [e]
    exacts [trivial, Prog.Calls.map (Prog.Calls.map (Off.lookup ..)), ⟨le_rfl, fun _ => trivial⟩]
  case seed p k' s =>
    simp only [Keygen.answer]
    split
    exacts [Prog.Calls.map (vals_off prf hm ..), trivial]
  all_goals exact trivial
theorem link_off (r i rd j w x T) : Off (Keygen.Wire.linkHost Mac prf c m .byRecord r i rd j w x T) := by
  cases x <;> simp only [Keygen.Wire.linkHost, ite_self, Keygen.Wire.linkAt]
  · split
    exacts [Prog.Calls.map (Prog.Calls.map (vals_off prf hm ..)), trivial]
  · split
    exacts [Prog.Calls.map (Prog.Calls.map (vals_off prf hm ..)), trivial]
  · exact .serve (answer_off prf c hm r i) _ _
theorem deliver_off (r i bad honest xs) : Off (Keygen.Wire.deliver D nm Mac prf c expandA m .byRecord r i bad honest xs) := by
  have z {α} (p : Keygen.Wire.LProg G L' α) (r rd j w T) := Off.serve (link_off Mac prf c hm r i rd j w) p T
  refine bind0 ?_ fun ⟨ib, r'⟩ => bind0 ?_ fun ⟨o, r''⟩ => ?_
  · unfold Keygen.Wire.receive
    dsimp only
    split
    exacts [trivial, bind0 (z ..) fun _ => bind0 (z ..) fun _ => trivial]
  · cases ib
    exacts [trivial, Prog.Calls.map (Off.serve (answer_off prf c hm r' i) _ _)]
  · cases o
    exacts [trivial, Prog.Calls.map (bind0 (z ..) fun _ => bind0 (z ..) fun _ => trivial)]
end Off
variable {mode : ℕ → Mode G κ (Both L L') (H × Name) fun _ => Rec G L L'}
  (hm : ∀ k, (mode k).kem = .uniform ∧ Plain (mode k).pair ∧ Plain (mode k).vals) {A : Keygen.Wire.Adversary G κ (Raw L)} {n : ℕ}
include hm
theorem solver_runs (hn : A.Calls (fun x => x matches .inr (.start _)) n) :
    (aside Keygen.Call.law ((Keygen.Wire.play D nm Mac prf c expandA mode (fun _ => .byRecord) A).via swap)).Calls atRun
      (1000 * (20 * n)) := by
  refine aside_calls _ ?_
  rw [Keygen.Wire.play, via_map, via_serve]
  refine .map ((Couple.calls_serve (Inv := fun _ => True) (pot := fun s => (s.map (runLeft c fun _ => 1000)).sum) ?_
    (Couple.spent_two 20000 0 hn hn) (s := []) trivial).mono (by simp; omega))
  intro x s _
  have ok := (host_ok D nm Mac prf c expandA hm x s).2
  rcases x with x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact ⟨0, Nat.zero_le _, ok, fun _ => ⟨trivial, by simp⟩⟩
  · refine ⟨0, Nat.zero_le _, ok, leaves_via ?_ _⟩
    exact leaves_bind (Couple.leaves_draw c (fun _ => 1000) roles) fun r e => ⟨trivial, by simp [e]⟩
  · revert ok
    simp only [Keygen.Wire.host]
    split
    · exact fun _ => ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    rename_i r hr
    split_ifs with h
    · exact fun _ => ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    have l := Couple.le_sum_map (runLeft c fun _ => 1000) hr
    refine fun ok => ⟨1000, ?_, ok, leaves_via ?_ _⟩
    · have := Whole.Kmac.left_after c 1000 h rfl (o := none) nofun 0
      omega
    · refine leaves_map _ (leaves_mono (leaves_deliver D nm Mac prf c expandA (mode k) r h bad honest xs) fun y hy => ⟨trivial, ?_⟩)
      have := Couple.sum_map_set (runLeft c fun _ => 1000) hr y.2
      dsimp only; omega
  · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
  · refine ⟨0, Nat.zero_le _, ok, leaves_via ?_ _⟩
    simp only [Keygen.Wire.host, Keygen.host]
    split
    · exact ⟨trivial, by simp⟩
    rename_i r hr
    split_ifs
    · exact ⟨trivial, by simp⟩
    · refine leaves_map _ (leaves_bind (any_leaves _) fun v _ => ⟨trivial, ?_⟩)
      have := Couple.sum_map_set (runLeft c fun _ => 1000) hr { r with tables := v.2 }
      have e : runLeft c (fun _ => 1000) { r with tables := v.2 } = runLeft c (fun _ => 1000) r := rfl
      dsimp only; omega
    · exact ⟨trivial, by simp⟩
  · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
theorem solver_reads {w : ℕ} (hw : w = 1 ∨ ∀ k, (mode k).vals = .byF) (hr : A.Calls (fun x => x matches .inr (.batch ..)) n) :
    (aside Keygen.Call.law ((Keygen.Wire.play D nm Mac prf c expandA mode (fun _ => .byRecord) A).via swap)).Calls (!atRun ·)
      (w * n) := by
  refine aside_calls _ ?_
  rw [← one_mul (w * n)]
  refine Prog.Calls.via (o := fun | .inl _ => false | .inr y => y.2.isLeft) ?_ (.map (hr.serve (fun x s => ?_) _))
  · rintro (x | ⟨h, x | x⟩) <;> exact ⟨le_rfl, fun _ => trivial⟩
  rcases x with x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact fun _ _ _ => trivial
  · simp only [Keygen.Wire.host]
    split
    · trivial
    split
    · trivial
    exact .map (Prog.Calls.mono (deliver_off D nm Mac prf c expandA (hm k) ..) (Nat.zero_le _))
  · trivial
  · simp only [Keygen.Wire.host, Keygen.host]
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
    · exact .map (Prog.Calls.bind_le (a := 0) (b := 0) (.map (Off.lookup ..)) (fun _ => trivial) (Nat.zero_le _))
    · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
omit hm
theorem shared_runs (hn : A.Calls (fun x => x matches .inr (.start _)) n) :
    (Keygen.Wire.toPrfShared D nm Mac prf c expandA A).Calls atRun (1000 * (20 * n)) := by
  rw [shared_eq]; exact solver_runs D nm Mac prf c expandA (fun k => ⟨rfl, .inr (.inr ⟨fun _ => k, rfl⟩), .inl rfl⟩) hn
theorem pair_runs (hn : A.Calls (fun x => x matches .inr (.start _)) n) :
    (Keygen.Wire.toPrfPair D nm Mac prf c expandA A).Calls atRun (1000 * (20 * n)) := by
  rw [pair_eq]; exact solver_runs D nm Mac prf c expandA (fun k => ⟨rfl, .inr (.inl rfl), .inr (.inr ⟨fun s => (k, s), rfl⟩)⟩) hn
theorem queries : Queries := fun G κ L L' ι D nm Mac prf c expandA A n r sign hn hr => by
  have e : 1000 * (20 * n) = 20000 * n := by ring
  refine ⟨(toKmac_calls ι (shared_runs D nm Mac prf c expandA hn) (b := 0 * r) ?_ sign).mono (by simp [e]),
    (toKmac_calls ι (pair_runs D nm Mac prf c expandA hn) (b := 1 * r) ?_ sign).mono (by rw [one_mul, e])⟩
  · rw [shared_eq]
    exact solver_reads D nm Mac prf c expandA (fun k => ⟨rfl, .inr (.inr ⟨fun _ => k, rfl⟩), .inl rfl⟩) (.inr fun _ => rfl) hr
  · rw [pair_eq]
    exact solver_reads D nm Mac prf c expandA (fun k => ⟨rfl, .inr (.inl rfl), .inr (.inr ⟨fun s => (k, s), rfl⟩)⟩) (.inl rfl) hr
theorem terms : Terms := fun G κ L L' ι D nm Mac K c expandA A d hA => by
  refine ⟨term_le ι K (blind G κ L L' D nm Mac _ c expandA A).1 ?_, term_le ι K (blind G κ L L' D nm Mac _ c expandA A).2 ?_⟩
  · rw [shared_eq]
    exact solver_calls D nm Mac _ c expandA (fun k => ⟨rfl, .inr (.inr ⟨fun _ => k, rfl⟩), .inl rfl⟩)
      (hA.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
  · rw [pair_eq]
    exact solver_calls D nm Mac _ c expandA (fun k => ⟨rfl, .inr (.inl rfl), .inr (.inr ⟨fun s => (k, s), rfl⟩)⟩)
      (hA.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
theorem perRun : PerRun := fun G κ L L' ι D nm Mac K c expandA A n hA => by
  intro prf S S'
  obtain ⟨-, a, b⟩ := keys G κ L L' ι D nm Mac K prf c expandA A n hA
  have a' := term_le ι K (blind G κ L L' D nm Mac prf c expandA A).1 (shared_runs D nm Mac prf c expandA hA)
  have b' := term_le ι K (blind G κ L L' D nm Mac prf c expandA A).2 (pair_runs D nm Mac prf c expandA hA)
  rw [a] at a'; rw [b] at b'
  rw [Nat.cast_mul, Nat.cast_ofNat] at a' b'
  exact ⟨a', b'⟩

/-! ## Forgeries -/
theorem loss_le (K : PairKey → Bytes × ℕ → Fin 256) (d q : ℕ) (hA : A.Calls (fun x => x matches .inr (.start _)) 1) :
    keygenLoss c D nm Mac (joint L K (design L' ι K)) expandA A d q ≤ oneKeyLoss ι K c D nm Mac expandA A d q := by
  obtain ⟨h1, h2⟩ := perRun G κ L L' ι D nm Mac K c expandA A 1 hA
  have m := manyKeys _ _ _ _ _ _ Env.closed Mac _ 28 (handles_of_calls (T := ∅) (toPrfMac_few D nm Mac (joint L K (design L' ι K)) c
    expandA (n := 1) (hA.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))) (by simp))
  have : (20 : ℝ) / 2 ^ 306 = 20 * (1 : ℕ) / 2 ^ 307 + 20 * (1 : ℕ) / 2 ^ 307 := by
    rw [show (2 : ℝ) ^ 307 = 2 ^ 306 * 2 from pow_succ _ _]; generalize (2 : ℝ) ^ 306 = x; push_cast; ring
  unfold keygenLoss oneKeyLoss
  rw [m]
  dsimp only
  linarith
theorem realizes_of (u : Bytes.Realizes) : Realizes := by
  intro _ H expandA G κ F M e e' L L' C D nm Mac K ι c strong B J d q m r b hG hB hc hw W Fw prf S
  exact (u H expandA G κ F M e e' L L' C D nm Mac Fw prf c strong B J d q m r b hG hB hc hw).trans
    (Finset.sum_le_sum fun j _ => add_le_add le_rfl (loss_le ι D nm Mac c expandA K d q
      ((oneRun_calls c D nm Mac prf expandA e e' Fw H C strong j B hB).1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))))
theorem unforgeable_of (u : Bytes.Unforgeable) : Unforgeable := by
  intro K _ H expandA G κ F M e e' L L' C D nm Mac ι c B J d q m r N P b hG hB hc hw hN hP W Fw prf B' w rare
  have k (s j) := loss_le ι D nm Mac c expandA K d q
    ((oneRun_calls c D nm Mac prf expandA e e' Fw H C s j B hB).1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
  obtain ⟨a, b'⟩ := u H expandA G κ F M e e' L L' C D nm Mac Fw prf c B J d q m r N P b hG hB hc hw hN hP
  exact ⟨a.trans (Finset.sum_le_sum fun j _ => add_le_add le_rfl (add_le_add le_rfl (k false j))),
    b'.trans (Finset.sum_le_sum fun j _ => add_le_add le_rfl (add_le_add le_rfl (k true j)))⟩
end Nunatak.Whole.Bytes.Kmac
