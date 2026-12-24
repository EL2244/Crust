import Channels.Proof.Composite
/-! The game can be played and won, and the premise on fresh values can be met. -/
noncomputable section
namespace Channels.Witness
open Common Consensus Classical Channels

def zero : Key := .replicate 32 0
/-- A control: all keys are constant, and a signature is its message. -/
def toy : Setting where
  hash _ _ := .replicate 48 0
  keyLen := 1
  keygen := .pure ([7], [7])
  sign _ m := .pure (some m)
  verify _ m sig := sig = m
  seeds := .pure []
  coins := .pure []
  ekLen := 0
  ctLen := 0
  pub _ := []
  valid _ := True
  opens _ := True
  enc _ _ := ([], zero)
  dec _ _ := zero
  pub_len _ := rfl
  enc_len _ _ := rfl
  digests := false
  kdf _ _ := (zero, zero, zero)

/-- An honest run of a party that dials itself, and then a test of the listener's key. -/
def script : Adversary := do
  let _ ← call Call.draw
  let _ ← call (Call.dial 0 [] [7])
  let _ ← call (Call.listen 0 [] [7] [])
  let _ ← call (Call.synAck 0 [] (frame listenerLabel [7, 7]) zero.1)
  let _ ← call (Call.ack 1 (frame dialerLabel [7, 7]) zero.1)
  let k ← call (Call.test 1)
  pure (k = some zero.1)

theorem ex_script (fake : Option Key) (P : Prop × State → Prop) : ∃ st : State, (Timely 2 st ∧ Fresh st) ∧ Matched st 1 0 ∧ Matched st 0 1 ∧
    ex (close toy 1 (run toy 2 0 fake script)) (fun x => Consensus.ind (P x)) =
      Consensus.ind (P ((fake.getD zero).1 = zero.1, st)) := by
  let d : Session := ⟨0, true, [], [7], [7], [], [], some [], some (zero, zero, zero), some 2, True,
    Unsafe toy ⟨[[7]], [], [], [], none, False⟩ [7], False⟩
  let l : Session := ⟨0, false, [], [7], [7], [], [], some [], some (zero, zero, zero), some 2, True,
    Unsafe toy ⟨[[7]], [], [], [], none, False⟩ [7], False⟩
  have safe : ¬ Unsafe toy ⟨[[7]], [], [], [], none, False⟩ [7] := by
    simp only [Unsafe, not_or, not_not]
    exact ⟨⟨0, [7], rfl, rfl⟩, by simp⟩
  have p : Partner d l := by simp [Partner, d, l]
  have link : ∀ x, Link ⟨[[7]], [], [], [d, l], some 1, x⟩ 0 1 := fun _ =>
    ⟨d, l, 2, rfl, rfl, rfl, p, trivial, by omega, rfl, by omega⟩
  refine ⟨⟨[[7]], [], [], [d, l], some 1, False⟩, ⟨?_, 1, l, rfl, ⟨l, rfl, trivial, safe⟩, rfl, id, ?_⟩,
    ⟨.inr (link _), ?_⟩, ⟨.inl (link _), ?_⟩, ?_⟩
  · rintro a b ⟨s, t, e, -, ht, -⟩ -
    have := lt_of_get ht
    exact ((Finset.card_filter_le _ _).trans (Finset.card_range _).le).trans_lt this
  · intro t ht _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact id
  · intro b s t hs ht q
    cases hs
    match b, ht with
    | 0, _ => rfl
    | 1, ht => cases ht; exact absurd rfl q.1
  · intro b s t hs ht q
    cases hs
    match b, ht with
    | 0, ht => cases ht; exact absurd rfl q.1
    | 1, _ => rfl
  · simp [close, run, script, answer, store, start, toy, real, State.add, State.put, name, Verifies, keyOf, bare, wrap,
      Session.signed, Session.body, PMF.pure_apply, tsum_ite_eq, d, l, Unsafe, Named, Partner]

/-- In the honest run both sessions are matched and the tested one is fresh. With constant keys the adversary wins. -/
theorem control : wins toy 2 0 1 2 true script = 1 ∧ wins toy 2 0 1 2 false script = 1 / Fintype.card Key := by
  have e : ∀ b : Bool, wins toy 2 0 1 2 b script =
      (∑' r, unif Key r * Consensus.ind (((if b then none else some r).getD zero).1 = zero.1)).toReal := fun b => by
    simp only [wins, chance_eq, bind_eq, map_eq, sample_eq, draw_bind, ret_bind, ex_draw, ex_bind, ex_ret]
    refine congrArg ENNReal.toReal (tsum_congr fun r => congrArg _ ?_)
    obtain ⟨st, f, -, -, h⟩ := ex_script (if b then none else some r) (Wins 2)
    rw [h]; simp [Wins, f]
  refine ⟨by simp [e, Consensus.ind], ?_⟩
  have one : ∑' r : Key, unif Key r * Consensus.ind (r.1 = zero.1) = unif Key zero := by
    rw [tsum_eq_single zero fun r ne => mul_eq_zero_of_right _ (Consensus.ind_false fun x => ne (Subtype.ext x)),
      Consensus.ind_true rfl, mul_one]
  refine (e false).trans ((congrArg ENNReal.toReal one).trans ?_)
  rw [unif_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- A forged SynAck with no listener. -/
def forgery : Adversary := do
  let _ ← call Call.draw
  let _ ← call (Call.dial 0 [] [7])
  let _ ← call (Call.synAck 0 [] (frame listenerLabel [7, 7]) zero.1)
  pure True
/-- Where signatures can be forged, a clean dialer accepts with no partner. -/
theorem forged : chance ((fun r => Broken r.2) <$> close toy 1 (run toy 2 0 none forgery)) = 1 := by
  rw [chance_map]
  simp [close, run, forgery, answer, store, start, toy, real, State.add, State.put, name, Verifies, keyOf, bare, wrap,
    Session.signed, Session.body, PMF.pure_apply, tsum_ite_eq, Unsafe, Named]
  rw [Consensus.ind_true, ENNReal.toReal_one]
  refine .inr ⟨0, ⟨_, rfl, trivial, fun h => h 0 rfl⟩, ?_⟩
  rintro ⟨b, (⟨s, t, e, -, ht, -, -, -, lt, -⟩ | ⟨s, t, e, -, -, -, -, -, lt, -⟩), -⟩
  · have := lt_of_get ht
    simp at this; omega
  · omega

/-- A forged Ack before the dialer accepts. -/
def early : Adversary := do
  let _ ← call Call.draw
  let _ ← call (Call.dial 0 [] [7])
  let _ ← call (Call.listen 0 [] [7] [])
  let _ ← call (Call.ack 1 (frame dialerLabel [7, 7]) zero.1)
  let _ ← call (Call.synAck 0 [] (frame listenerLabel [7, 7]) zero.1)
  pure True
/-- A listener ahead of its partner is counted, and the honest order is not. -/
theorem rushed : chance ((fun r => r.2.rushed) <$> close toy 1 (run toy 2 0 none early)) = 1 ∧
    chance ((fun r => r.2.rushed) <$> close toy 1 (run toy 2 0 none script)) = 0 := by
  have x : ∃ x : ℕ, [[(7 : Fin 256)]][x]? = some [7] := ⟨0, rfl⟩
  constructor <;> rw [chance_map] <;>
    simp [close, run, early, script, answer, store, start, toy, real, State.add, State.put, name, Verifies, keyOf, bare,
      wrap, Session.signed, Session.body, PMF.pure_apply, tsum_ite_eq, Unsafe, Named, Partner, Consensus.ind, x]
  rw [tsum_eq_single (some (frame dialerLabel [7, 7])) fun b h => by simp [h]]; simp

def fix (x : Bytes) : Scalar := if h : x.length = 98 then ⟨x, h⟩ else .replicate 98 0
theorem fix_val (k : Scalar) : fix k.1 = k := dif_pos k.2
def add (a b : Scalar) : Coordinate := .ofFn fun i => a.get (i.castLE (by omega)) + b.get (i.castLE (by omega))
/-- Parts whose points determine their draws and begin with the byte 4, which the test asks, and whose two sides agree. -/
def parts : Parts where
  inner := ⟨_, _, 0, 0, fun _ => [], fun _ => True, fun _ => True, fun _ _ => ([], zero), fun _ _ => zero, fun _ => rfl,
    fun _ _ => rfl⟩
  point p := p.head? = some 4
  dh x p := add (fix x) (fix (p.tail.take 98))
  base x := ⟨4 :: ((fix x).1 ++ .replicate 34 0), by simp⟩
  combine k _ := k
  seeds := rfl
  coins := rfl
theorem back (x : Bytes) : fix ((parts.base x).1.tail.take 98) = fix x := by
  show fix (((fix x).1 ++ _).take 98) = _
  rw [List.take_left' (fix x).2, fix_val]
theorem spread : (∀ P, chance ((fun x : Scalar => parts.base x.1 = P) <$> sample (unif Scalar)) ≤ 1 / Fintype.card Scalar) ∧
    (∀ x y, parts.dh x (parts.base y).1 = parts.dh y (parts.base x).1) ∧ ∀ x, parts.point (parts.base x).1 := by
  refine ⟨fun P => ?_, fun x y => ?_, fun _ => rfl⟩
  · rw [chance_map]
    simp only [sample_eq, ex_draw, ex_ret]
    rw [tsum_eq_single (fix (P.1.tail.take 98)) fun r ne =>
      mul_eq_zero_of_right _ (Consensus.ind_false fun e => ne (by rw [← e, back, fix_val]))]
    refine (ENNReal.toReal_mono (by simp) (mul_le_of_le_one_right' (Consensus.ind_le_one _))).trans ?_
    simp only [unif_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, le_refl]
  · show add _ (fix _) = add _ (fix _)
    rw [back, back]
    exact List.Vector.ext fun i => by simp [add, add_comm]

end Channels.Witness
