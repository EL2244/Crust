import Refine.Nunatak.Proof.Keygen.Bound.Call
/-! # Each move gives one reply on the public calls and in the model, and keeps the relation -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Function Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Game (Tables Points Takes Rec Coded onto value zeros rustRoles value_of_spec party_val isRoles_rust hashes seedOf)
open Linked (Outside Identity)

variable {B : Hashes} {Yb : Type} [Fintype Yb] [Nonempty Yb] {h : Coded} {C : Outside B} {T : Tables B}
  {F : Str32 → Name → Rec Yb × KRec field} {c : Party} {keys : Identity}
theorem matched_share (k i) : Matched h C T F c keys (Inv C T c keys) (.share k i) := fun w N rs I => by
  refine .ret ⟨?_, I⟩
  show (if i = c then none else ((w.runs.map (·.toTable))[k]?).bind _) =
    Option.map _ (if i = c then none else ((rs.map (·.run))[k]?).bind fun r => (r.party i).kept)
  by_cases z : i = c
  · rw [if_pos z, if_pos z, Option.map_none]
  rw [if_neg z, if_neg z, List.getElem?_map, List.getElem?_map]
  rcases I.cases k with ⟨a, -, d⟩ | ⟨t, n, R, a, -, d, M⟩ <;> rw [a, d]
  · rfl
  have ph : Game.PhaseAt _ _ _ (t.phase i) := M.game.phase i z
  simp only [Option.map_some, Option.bind_some]
  rcases live : t.phase i with x | y | _ <;> rw [live] at ph
  · rw [show (R.run.party i).kept = none from ph.1.place.2.2.2, Option.map_none]
  · obtain ⟨⟨sh, m, S⟩, -⟩ := ph
    rw [show (R.run.party i).kept = some sh from m, Option.map_some]
    exact congrArg some (Game.seen_eq S (M.game.self i z).1)
  · rw [show (R.run.party i).kept = none from ph.1, Option.map_none]
theorem matched_batch (k i p x) : Matched h C T F c keys (Inv C T c keys) (.batch k i p x) := fun w N rs I => by
  unfold below host relay modelHost Engine.Keygen.Bind.host Engine.Keygen.Bind.read Engine.Keygen.Wire.host Engine.Keygen.host Game.host
  simp only [askModel, serve_map, serve_call, World.plain, List.getElem?_map]
  rcases I.cases k with ⟨a, -, d⟩ | ⟨t, n, R, a, -, d, M⟩ <;>
    simp only [a, d, Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, ite_self]
  · exact .ret ⟨rfl, I⟩
  by_cases z : i = c ∨ p = i
  · rw [if_pos z, if_pos (z.imp_right .inl)]
    exact .ret ⟨rfl, I⟩
  obtain ⟨z, z'⟩ := not_or.1 z
  have ph : Game.PhaseAt _ _ _ (t.phase i) := M.game.phase i z
  simp only [z, z', false_or, if_false]
  rcases live : t.phase i with y | y | _ <;> rw [live] at ph
  · rw [if_pos (Option.isNone_iff_eq_none.2 ph.1.place.2.2.2)]
    exact .ret ⟨rfl, I⟩
  · obtain ⟨⟨sh, m, S⟩, -⟩ := ph
    have e : read32 (bytes (y.keys.val[p.val]!).val) = (R.run.party i).keys p := (congrArg read32 (S.keys p)).trans (read32_str32' _)
    rw [if_neg (by rw [show (R.run.party i).kept = some sh from m]; simp)]
    simp only [e]
    split <;> exact .ret ⟨rfl, I⟩
  · rw [if_pos (Option.isNone_iff_eq_none.2 ph.1)]
    exact .ret ⟨rfl, I⟩
theorem matched_opens (k i) : Matched h C T F c keys (Inv C T c keys) (.opens k i) := fun w N rs I => by
  unfold below host relay modelHost Engine.Keygen.Bind.host
  simp only [askModel, serve_map, serve_call]
  rcases I.cases k with ⟨a, -, d⟩ | ⟨t, n, R, a, b, d, M⟩ <;> simp only [a, d]
  · exact .ret ⟨rfl, I⟩
  split
  · exact .ret ⟨rfl, I⟩
  rename_i z
  refine .ret ⟨congrArg some (Prod.ext (M.extra i z).fresh.symm (congrFun M.game.coins i)), I.set ?_ (Game.set_same b).symm⟩
  exact ⟨M.game, by rw [M.note], M.roles, M.extra, M.formed⟩
variable (G : ∀ n cs, @Calls (onto B (C.H T n cs)) (C.X T n cs))
  (D : ∀ n cs own, let H := onto B (C.H T n cs)
    @BindCalls H (C.X T n cs) (Holds H own) (fun x st => next H own st (early H x st)) 9 fun st => roleByte st.roles)
  (P : Points B T) (K : Takes B) (E : Game.Expands B F) (ks : Linked.Keyed keys)
include G ks in
theorem matched_start (ρ) : Matched h C T F c keys (Inv C T c keys) (.start ρ) := fun w N rs I => by
  rw [host_start C T F c ks.2]
  refine .draw _ fun fresh => .draw _ fun coins => .right _ fun key => .ret ⟨rfl, by simp [I.1], by simp [I.2.1], fun k t n R a b d => ?_⟩
  by_cases l : k < w.runs.length
  · rw [List.getElem?_append_left (by first | exact l | simpa [I.1, I.2.1] using l)] at a b d
    exact I.2.2 k t n R a b d
  rw [List.getElem?_append_right (by first | omega | simpa [I.1, I.2.1] using l)] at a b d
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? a)
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? b)
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? d)
  refine ⟨⟨⟨rfl, rfl⟩, rfl, fun i _ => ⟨rfl, rfl, fit_init .., rfl⟩, fun i _ => ?_, fun _ _ r _ => ?_⟩, rfl, rfl,
    fun _ _ => ⟨rfl, nofun, fun _ => rfl, rfl, nofun⟩, fun _ _ a => nomatch a⟩
  swap
  · show (if r = 1 then none else none : Option Bytes).elim _ _
    rw [ite_self]; rfl
  letI := C.X T (fresh i) (coins i)
  obtain ⟨r, e, p⟩ := value_of_spec ((G (fresh i) (coins i)).new ⟨BitVec.ofNat _ i⟩ (rustRoles ρ) Game.zeros 0#u64)
  show Game.PhaseAt _ _ _ ((value _).join.elim .stopped .live)
  rw [e]
  rcases r with _ | x
  · exact absurd ⟨(party_val i).trans_lt i.isLt, ρ, isRoles_rust ρ⟩ p
  obtain ⟨j, σ, a, b, p⟩ := p
  obtain rfl : i = j := Fin.ext ((party_val i).symm.trans a)
  obtain rfl : ρ = σ := Equiv.ext fun r => Fin.ext (by
    have := isRoles_rust ρ
    fin_cases r
    exacts [this.1.symm.trans b.1, this.2.1.symm.trans b.2.1, this.2.2.symm.trans b.2.2])
  exact ⟨(congrArg (fun n => Holds (hashes T (coins i) C.toOutside (fresh i)) (seedOf T (coins i) C.toOutside (fresh i)) x
    (PState.init i ρ n)) (C.own T (fresh i) (coins i)).1).mp p, rfl⟩
include G D P K E ks in
theorem matched_deliver (k i bad src) : Matched h C T F c keys (Inv C T c keys) (.deliver k i bad src) := fun w N rs I => by
  unfold below host relay
  rcases I.cases k with ⟨a, b, -⟩ | ⟨t, n, R, a, b, d, M⟩ <;> simp only [a, b]
  · exact .pure ⟨rfl, I⟩
  by_cases l : 2 ^ 30 ≤ bad.length
  · simp only [l, or_true, if_true]
    split <;> exact .pure ⟨rfl, I⟩
  simp only [l, or_false, if_false, askModel, serve_seq, serve_call]
  by_cases z : i = c
  · rw [host_done d (.inl z)]
    split <;> (try rw [if_pos z]) <;> exact .pure ⟨rfl, I⟩
  have ph : Game.PhaseAt _ _ _ (t.phase i) := M.game.phase i z
  rcases live : t.phase i with x | y | _ <;> rw [live] at ph
  swap; · rw [host_done d (.inr ph.2)]; exact .pure ⟨rfl, I⟩
  swap; · rw [host_done d (.inr ph.2)]; exact .pure ⟨rfl, I⟩
  obtain ⟨me, -, fit, s⟩ := M.game.self i z
  obtain ⟨t', e, M'⟩ := called_eq G D P K E ks I M z live l src
  have going : ¬ (R.run.party i).done := by
    have := ph.1.place.2.2.1
    rintro (k | k)
    · exact absurd (ph.2.symm.trans k) (by simp)
    · exact absurd this (by omega)
  have xs : x.step.val = (R.run.party i).stage := ph.1.place.2.1
  simp only [z, if_false, e, s, xs, M.game.roles.2, host_deliver E d z me going fit, pure_bind]
  rw [marked_fst] at M' ⊢
  unfold stepOn markOn at M'
  unfold stepOn
  generalize stepAt T F c rs R i _ _ _ src _ = o at M' ⊢
  rcases o with _ | o
  · exact .pure ⟨rfl, I.set M' (Game.set_same b).symm⟩
  · exact .pure ⟨rfl, I.set M' (congrArg (fun ρ => N.set k ⟨ρ, _⟩) M.game.roles.2.symm)⟩
omit [Fintype Yb] [Nonempty Yb] in
include ks in
/-- Two digests collide in the model's sense exactly when the hash takes one value at two inputs. -/
theorem clash_iff (names : Names B) {N : List (Engine.Keygen.Bind.Note (kem B))} (f : ∀ m ∈ N, Formed keys m) :
    Engine.Keygen.Bind.Collides N ↔ Clash B keys N := by
  constructor
  · rintro ⟨n, a, n', a', i, i', d, e, e', ne⟩
    obtain ⟨x, l⟩ := f n a i d e
    obtain ⟨x', l'⟩ := f n' a' i' d e'
    refine ⟨n, a, n', a', i, i', by rw [e]; rfl, by rw [e']; rfl, fun same => ne ?_, x.symm.trans x'⟩
    have small (ρ : Roles) : roleByte ρ < 256 := by have := (ρ 0).isLt; have := (ρ 1).isLt; unfold roleByte; omega
    obtain ⟨b, -, g⟩ := names _ _ _ _ _ _ (small _) (small _) (fun p => ⟨ks.2 p, ks.2 p⟩) (fun p => ⟨l p, l' p⟩) same
    refine Prod.ext (?_ : n.roles = n'.roles) g
    revert b
    generalize n.roles = ρ, n'.roles = σ
    revert ρ σ
    unfold roleByte
    decide
  · rintro ⟨n, a, n', a', i, i', e, e', ne, same⟩
    obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨d', e'⟩ := Option.isSome_iff_exists.1 e'
    obtain rfl : d = d' := str64_injective ((f n a i d e).1.trans (same.trans (f n' a' i' d' e').1.symm))
    refine ⟨n, a, n', a', i, i', d, e, e', fun p => ne ?_⟩
    unfold hashed
    rw [(Prod.mk.inj p).1, (Prod.mk.inj p).2]
include G D P K E ks in
/-- **Each move matches.** -/
theorem matched (m) : Matched h C T F c keys (Inv C T c keys) m := by
  cases m with
  | start ρ => exact matched_start G ks ρ
  | deliver k i bad src => exact matched_deliver G D P K E ks k i bad src
  | share k i => exact matched_share k i
  | batch k i p x => exact matched_batch k i p x
  | opens k i => exact matched_opens k i
  | oracle z => exact fun w N rs I => .ret ⟨rfl, I⟩
theorem steps (G : Generates) (D : Keygen.Bound) : Steps := fun W _ B C T _ _ _ _ c keys P K E ks =>
  ⟨Inv C T c keys, ⟨rfl, rfl, fun _ _ _ _ a => nomatch a⟩,
    fun _ _ _ I => ⟨I.notes, clash_iff (B := B) ks (@D W (C.X T 0 fun _ => (0, 0)) _ (C.runs T _ _ P)).2.2.1 I.formed⟩,
    matched (fun n cs => (@G W (C.X T n cs) _ (C.runs T n cs P)).2.1) (fun n cs => (@D W (C.X T n cs) _ (C.runs T n cs P)).1) P K E ks⟩

end Refine.Nunatak.Keygen.Bound
