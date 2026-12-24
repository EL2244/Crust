import MoulinMajority.Adaptive.OnBytes.Witness.Runs.HandPlan
import MoulinMajority.Adaptive.OnBytes.Witness.Run.MachSec
import MoulinMajority.Witness.ResharingOnBytes.BMachTable
/-! # The table, and the answers of the safe at this table -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand
open Classical Finset Function Shared.Games Common Moulin.Proof
open MoulinMajority.ByteMove.Hand (Tri Sit Streams mark)
open MoulinMajority.Adaptive.OnBytes.Witness.Run (sup_bind sup_map)
open Moulin.Proof.Box (Ora X)
variable {β γ : Type} (S : Streams) (g : MoulinMajority.Oracles) (h : Bytes → Dig)

def machTab : Tab kit
  | .inl (.inl e) => e.elim
  | .inl (.inr (.inl e)) => e.elim
  | .inl (.inr (.inr o)) => g o
  | .inr (.inl (.inl (.hash y))) => h y
  | .inr (.inl (.inl (.g w y))) => S.gs w y
  | .inr (.inl (.inl (.prf _ w y))) => S.prf w y
  | .inr (.inl (.inr _)) => (0 : Stream)
  | .inr (.inr _) => (0 : Stream)
theorem mach_fair : Fair kit (machTab S g h) := by
  intro z
  rcases z with ((e | e | o) | ((f | e) | e))
  · exact e.elim
  · exact e.elim
  · show g o ∈ (Ora.law o).support
    cases o <;> simp [Ora.law]
  · show machTab S g h (.inr (.inl (.inl f))) ∈ (Fun.law f).support
    cases f <;> (simp only [Fun.law, PMF.support_uniformOfFintype]; exact Set.mem_univ _)
  · show (0 : Stream) ∈ (unif Stream).support
    simp
  · show (0 : Stream) ∈ (unif Stream).support
    simp
theorem vw_bind {tab : Tab kit} {st st' st'' : Stand six × (Lows kit).σ} {P : Low six β} {K : β → Low six γ} {a : β} {b : γ}
    (h1 : VWalk kit tab st P a st') (h2 : VWalk kit tab st' (K a) b st'') : VWalk kit tab st (P >>= K) b st'' := by
  unfold VWalk at *
  erw [serve_bind_]
  erw [raise_bind, fixed_bind, PMF.mem_support_bind_iff]
  exact ⟨(a, st'), h1, h2⟩
theorem vw_map {tab : Tab kit} {st st' : Stand six × (Lows kit).σ} {P : Low six β} (f : β → γ) {a : β} (h : VWalk kit tab st P a st') :
    VWalk kit tab st (f <$> P) (f a) st' := by
  rw [map_eq_bind_pure_comp]
  exact vw_bind h (vwalk_ret kit tab _ _)
/-- The safe's code over ML-KEM can give the reply y and the state lo'. -/
def Gives (p : Sf six (β × Safe six)) (ρ : Ring six) (y : β) (lo' : (Lows kit).σ) : Prop :=
  ((y, lo'.1), lo'.2) ∈ (fixed (fun z => machTab S g h (.inr z)) (raise (p.serve ((ring kit false).inner (safe kit true).V) ρ))).support
theorem fixed_right (tab : Tab kit) (p : Prog (Empty ⊕ (Lows kit).Z) (Two Nothing (Lows kit).V) β) :
    fixed tab (raise (right p : Prog (Empty ⊕ LZ kit) (Two Nothing (LV kit)) β)) = fixed (fun z => tab (.inr z)) (raise p) := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg p.bind (funext ih)
  | ask o f ih =>
    cases o with
    | inl e => exact e.elim
    | inr z => exact ih _
variable {S g h}
theorem Gives.walk {x : SecretCall six} {lo : (Lows kit).σ} {y lo'} (u : Gives S g h (lo.1.answer kit true x) lo.2 y lo') (z : Stand six) :
    VWalk kit (machTab S g h) (z, lo) (safely x) y (z, lo') := by
  refine vwalk_ask kit _ (y := .inr x) (r := y) (st' := (z, lo')) ?_ (vwalk_ret kit _ _ _)
  have a : (y, lo') ∈ (fixed (fun z => machTab S g h (.inr z)) (raise ((Lows kit).host x lo))).support :=
    sup_map (fun r : (x.Reply × Safe six) × Ring six => (r.1.1, r.1.2, r.2)) u
  rw [← fixed_right] at a
  exact sup_map (fun r : (x.Reply × Stand six) × (Lows kit).σ => (r.1.1, r.1.2, r.2)) (a := ((y, z), lo'))
    (sup_bind a ((PMF.mem_support_pure_iff _ _).2 rfl))
theorem Gives.ret (y : β) (s : Safe six) (ρ : Ring six) : Gives S g h (pure (y, s)) ρ y (s, ρ) := (PMF.mem_support_pure_iff _ _).2 rfl
theorem Gives.bind {p : Sf six (β × Safe six)} {K : β × Safe six → Sf six (γ × Safe six)} {ρ y lo' y' lo''} (u : Gives S g h p ρ y lo')
    (v : Gives S g h (K (y, lo'.1)) lo'.2 y' lo'') : Gives S g h (p >>= K) ρ y' lo'' := by
  unfold Gives at *
  erw [serve_bind_]
  erw [raise_bind, fixed_bind, PMF.mem_support_bind_iff]
  exact ⟨_, u, v⟩
theorem Gives.map {p : Sf six (β × Safe six)} (f : β × Safe six → γ × Safe six) {ρ y lo'} (u : Gives S g h p ρ y lo') :
    Gives S g h (f <$> p) ρ (f (y, lo'.1)).1 ((f (y, lo'.1)).2, lo'.2) := by
  rw [map_eq_bind_pure_comp]
  exact u.bind (Gives.ret _ _ _)
variable (S)
/-- The safe after a call of the source with the bytes v. -/
def sourced (s : Safe six) (v : Fin 64 → Fin 256) : Safe six := { s with
  hedge := (s.hedge.1, s.hedge.2 + 1), pos := 0, sources := s.sources ++ [⟨s.owner, s.hedge, some (List.ofFn v), []⟩]
  u := S.gs (label "source") (encode [List.ofFn v, s.hedge.1, le 8 s.hedge.2]) }
variable {S}
theorem gives_source (s : Safe six) (ρ : Ring six) (v) : Gives S g h (((), ·) <$> s.source true) ρ () (sourced S s v, ρ) :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨v, by simp, (PMF.mem_support_pure_iff _ _).2 rfl⟩
theorem next_in (s : Safe six) (n : ℕ) (hp : s.pos + n ≤ 2 ^ 25) : s.next true n = pure (s.u.read s.pos n, { s with pos := s.pos + n }) := by
  simp only [Safe.next, Safe.room, if_true]
  rw [if_neg (by omega)]
  rfl
theorem gives_next (s : Safe six) (ρ : Ring six) (n : ℕ) : ∃ y s', Gives S g h (s.next true n) ρ y (s', ρ) ∧ y.length = n ∧ s'.owner = s.owner ∧
    s'.names = s.names ∧ (s.pos + n ≤ 2 ^ 25 → y = s.u.read s.pos n) := by
  by_cases hp : 2 ^ 25 < s.pos + n
  · refine ⟨(sourced S s 0).u.read 0 n, { sourced S s 0 with pos := 0 + n }, ?_, by simp [Stream.read], rfl, rfl, fun c => absurd hp (by omega)⟩
    simp only [Safe.next, Safe.room, if_true]
    rw [if_pos hp]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, by simp, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  · rw [next_in s n (by omega)]
    exact ⟨_, _, Gives.ret _ _ _, by simp [Stream.read], rfl, rfl, fun _ => rfl⟩
variable (lo : (Lows kit).σ)
/-- A call has an answer that meets P, keeps the owner and the fallen hosts, and makes at most n encapsulations. -/
def Has (S : Streams) (g : MoulinMajority.Oracles) (h : Bytes → Dig) (lo : (Lows kit).σ) (x : SecretCall six) (n : ℕ) (P : x.Reply → List Bytes → Prop) : Prop :=
  ∃ y lo', Gives S g h (lo.1.answer kit true x) lo.2 y lo' ∧ P y lo'.1.names ∧ lo.1.names <+: lo'.1.names ∧
  lo'.1.owner = lo.1.owner ∧ lo'.2.down = lo.2.down ∧ lo'.2.made.length ≤ lo.2.made.length + n
theorem has_hash (y) : Has S g h lo (.hash y) 0 (fun x _ => x = List.ofFn (h y)) := ⟨_, lo, (PMF.mem_support_pure_iff _ _).2 rfl, rfl, List.prefix_rfl, rfl, rfl, le_rfl⟩
theorem has_commit (n b y) : Has S g h lo (.commitHash n b y) 0 (fun _ _ => True) := ⟨_, lo, (PMF.mem_support_pure_iff _ _).2 rfl, trivial, List.prefix_rfl, rfl, rfl, le_rfl⟩
theorem has_tag (n y) : Has S g h lo (.tag n y) 0 (fun x _ => x = MoulinMajority.ByteMove.Hand.zeros 32) :=
  ⟨(S.prf (label "echo") (encode y)).read 0 32, lo, (PMF.mem_support_pure_iff _ _).2 rfl, by
    rw [S.echo]; simp [Stream.read, MoulinMajority.ByteMove.Hand.zeros, Moulin.Engine.nth, List.map_const'], List.prefix_rfl, rfl, rfl, le_rfl⟩
theorem has_check (n y τ) : Has S g h lo (.check n y τ) 0 fun b _ => τ = MoulinMajority.ByteMove.Hand.zeros 32 → b = true :=
  ⟨decide (τ = (S.prf (label "echo") (encode y)).read 0 32), lo, (PMF.mem_support_pure_iff _ _).2 rfl, fun e => by
    rw [S.echo, e]; simp [Stream.read, MoulinMajority.ByteMove.Hand.zeros, Moulin.Engine.nth, List.map_const'], List.prefix_rfl, rfl, rfl, le_rfl⟩
theorem has_run (hrun : ∀ ys, (S.prf (label "run") (encode ys)).read 0 64 = mark ys) (n y) : Has S g h lo (.run n y) 0 fun x l => l.getD x [] = mark y :=
  ⟨_, (_, lo.2), (PMF.mem_support_pure_iff _ _).2 rfl, by
    show (lo.1.names ++ [(S.prf (label "run") (encode y)).read 0 64]).getD lo.1.names.length [] = _
    rw [List.getD_append_right _ _ _ _ le_rfl]; simp [hrun], List.prefix_append _ _, rfl, rfl, le_rfl⟩
theorem has_nonce : Has S g h lo .nonce 0 fun x _ => x.length = 64 ∧ (lo.1.pos = 0 → x = lo.1.u.read 0 64) :=
  let ⟨y, s', a, b, c, d, e⟩ := gives_next (S := S) (g := g) (h := h) lo.1 lo.2 64
  ⟨y, (s', lo.2), a, ⟨b, fun p => by rw [e (by omega), p]⟩, d ▸ List.prefix_rfl, c, rfl, le_rfl⟩
theorem has_seed : Has S g h lo .seed 0 fun x l => (l.getD x []).length = 64 := by
  obtain ⟨y, s', a, b, c, d, -⟩ := gives_next (S := S) (g := g) (h := h) lo.1 lo.2 64
  refine ⟨_, _, a.map _, ?_, d ▸ List.prefix_append _ _, c, rfl, le_rfl⟩
  show ((s'.names ++ [y]).getD s'.names.length []).length = 64
  rw [List.getD_append_right _ _ _ _ le_rfl]; simpa using b
theorem has_pair (i ct n x y) : Has S g h lo (.pair i ct n x y) 0 fun _ _ => True := by
  refine ⟨lo.1.pairs.length, ({ lo.1 with pairs := lo.1.pairs ++ [xor64 0 0], pairsOf := lo.1.pairsOf ++ [some i] },
    { lo.2 with tried := lo.2.tried ++ [(i, ct)] }), ?_, trivial, List.prefix_rfl, rfl, rfl, le_rfl⟩
  have e : lo.2.made.findIdx? (fun c => decide (false = true ∧ c.host = i ∧ c.ct = ct)) = none := by simp
  unfold Gives
  simp only [Safe.answer]
  cases lo.1.kems.getD n (.inr []) <;>
  · show _ ∈ (fixed _ (raise (right (lower (Ring.step kit false lo.2 _ _ _ (.theirs i ct (encode y)))) >>= _))).support
    simp only [Ring.step, e]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
theorem has_ask (f : Fun) : Has S g h lo (.ask f) 0 (fun x _ => MoulinMajority.ByteMove.Hand.Nice h (fun _ => True) (.ask f) x) := by
  cases f with
  | hash y => exact ⟨_, lo, (PMF.mem_support_pure_iff _ _).2 rfl, trivial, List.prefix_rfl, rfl, rfl, le_rfl⟩
  | prf key w y =>
    by_cases c : w = label "pair"
    · refine ⟨(0 : Stream), lo, ?_, trivial, List.prefix_rfl, rfl, rfl, le_rfl⟩
      simp only [Safe.answer, Safe.ask, if_pos c]; exact (PMF.mem_support_pure_iff _ _).2 rfl
    · refine ⟨S.prf w y, lo, ?_, trivial, List.prefix_rfl, rfl, rfl, le_rfl⟩
      simp only [Safe.answer, Safe.ask, if_neg c]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  | g w y =>
    cases e : lo.1.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y with
    | none =>
      refine ⟨S.gs w y, lo, ?_, fun e => e ▸ S.audit y, List.prefix_rfl, rfl, rfl, le_rfl⟩
      simp only [Safe.answer, Safe.ask, e]; exact (PMF.mem_support_pure_iff _ _).2 rfl
    | some x =>
      refine ⟨if y.drop (encode [x.1]).length = x.2.2.1 then headed 0 x.2.2.2 else 0, lo, ?_, fun a => ?_, List.prefix_rfl, rfl, rfl, le_rfl⟩
      · simp only [Safe.answer, Safe.ask, e]; exact (PMF.mem_support_pure_iff _ _).2 rfl
      · have u := List.find?_some e
        have := (of_decide_eq_true u).1
        rw [a] at this
        exact absurd this (by decide +kernel)
theorem has_enc (x : Sit ⊕ Bytes) (ho : lo.1.owner.isSome) (hd : lo.2.down = []) (hm : lo.2.made.length < 128) :
    Has S g h lo (.enc x) 1 fun y _ => ∃ x ∈ y, x.1.length = 1568 := by
  have len (pk c) : (kit.K.enc pk c).1.length = 1568 := by
    show (List.ofFn c ++ List.replicate 1536 0).length = 1568
    simp only [List.length_append, List.length_ofFn, List.length_replicate]
  obtain ⟨c, s', a, -, b, nm, -⟩ := gives_next (S := S) (g := g) (h := h) lo.1 lo.2 32
  rcases x with i | key
  · obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 ho
    have may : lo.2.May kit o i := ⟨mem_univ _, rfl, hd ▸ List.not_mem_nil, hd ▸ List.not_mem_nil, List.countP_le_length.trans_lt hm⟩
    let y := kit.K.enc (kit.K.gen (lo.2.seeds i)).1 (c.getD · 0)
    refine ⟨some (y.1, s'.kems.length), ({ s' with kems := s'.kems ++ [.inl lo.2.made.length] },
      { lo.2 with made := lo.2.made ++ [⟨o, i, y.1, List.ofFn y.2, List.ofFn fun n : Fin 32 => c.getD n 0⟩] }), ?_,
      ⟨_, rfl, len (kit.K.gen (lo.2.seeds i)).1 _⟩, nm ▸ List.prefix_rfl, b, rfl, by simp⟩
    simp only [Safe.answer, e, Option.elim_some, if_true]
    refine a.bind ?_
    show _ ∈ (fixed _ (raise (right (lower (Ring.step kit false lo.2 _ _ _ (.enc o i _))) >>= _))).support
    simp only [Ring.step, if_pos may]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  · exact ⟨_, _, a.map _, ⟨_, rfl, len key _⟩, nm ▸ List.prefix_rfl, b, rfl, Nat.le_succ _⟩
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand
