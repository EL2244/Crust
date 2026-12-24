import Rep3.Protocol.ValueListing
/-! Identities of replicated sharing, and what a layer does to one share. -/
namespace Faest.Rep3.Three.Val

theorem cross_sum (sh) (a b c x y z : K) :
    cross sh (a, b) (x, y) + cross sh (b, c) (y, z) + cross sh (c, a) (z, x) = (a + b + c) * (x + y + z) := by
  have := K.g_sq
  cases sh <;> simp only [cross, toShamir, ite_true, Bool.false_eq_true, ite_false] <;> generalize K.g = g at * <;> grind

theorem shamir_sum (a b c : K) : toShamir (a, b) + toShamir (c, a) + toShamir (b, c) = a + b + c := by
  have := K.g_sq
  simp only [toShamir]; generalize K.g = g at *; grind

theorem shamir_twist (a b c : K) : toShamir (a, b) + K.g * toShamir (b, c) + K.g * K.g * toShamir (c, a) = 0 := by
  have := K.g_sq
  simp only [toShamir]; generalize K.g = g at *; grind

theorem shamir_left {a b c m : K} (h : toShamir (c, a) + K.g * m + K.g * K.g * toShamir (b, c) = 0) :
    toShamir (c, a) + toShamir (b, c) + m = a + b + c := by
  have := K.g_sq
  simp only [toShamir] at *; generalize K.g = g at *; grind

theorem shamir_right {a b c m : K} (h : toShamir (b, c) + K.g * toShamir (c, a) + K.g * K.g * m = 0) :
    toShamir (b, c) + m + toShamir (c, a) = a + b + c := by
  have := K.g_sq
  simp only [toShamir] at *; generalize K.g = g at *; grind

/-- The state after a layer with the results `z` and the published values `m`. -/
def put (ps : List Product) (z m : Product → K) (s : State) : State := ps.foldl (init := s) fun s p =>
  let s := s.set (.result p.name) (z p)
  if p.masked then s.publish p.name (m p) else s

theorem state_layer (h : Hand) (w v ps sh) : (h.update w v (.layer ps sh)).state =
    put ps (fun p => unpack ps w p.name + h.mask p) (fun p => unpack (maskedOf ps) v p.name) h.state := rfl

variable {ps : List Product} {z m : Product → K} {s : State}

theorem put_cons (p) : put (p :: ps) z m s = put ps z m
    ⟨fun w => if w = .result p.name then z p else s.val w, fun n => if n = p.name ∧ p.masked = true then m p else s.pub n⟩ := by
  unfold put; rw [List.foldl_cons]; congr 1
  cases p.masked <;> simp [State.set, State.publish]

theorem put_val_other {w} (h : ∀ p ∈ ps, w ≠ .result p.name) : (put ps z m s).val w = s.val w := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => rw [put_cons, ih fun q m => h q (.tail _ m)]; exact ite_eq_right (h p (.head _))

theorem put_pub_other {n} (h : ∀ p ∈ ps, n ≠ p.name) : (put ps z m s).pub n = s.pub n := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => rw [put_cons, ih fun q m => h q (.tail _ m)]; exact ite_eq_right fun x => h p (.head _) x.1

theorem put_mem (nd : (ps.map (·.name)).Nodup) {p} (h : p ∈ ps) :
    (put ps z m s).val (.result p.name) = z p ∧ (p.masked = true → (put ps z m s).pub p.name = m p) := by
  induction ps generalizing s with
  | nil => cases h
  | cons q ps ih =>
    rw [put_cons]
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 h with rfl | h
    · have ne (q) (m : q ∈ ps) : p.name ≠ q.name := fun e => nd.1 (e ▸ List.mem_map_of_mem m)
      rw [put_val_other fun q m e => ne q m (Wire.result.inj e), put_pub_other ne]
      simp +contextual
    · exact ih nd.2 h

theorem put_pub_congr {z' t} (h : s.pub = t.pub) : (put ps z m s).pub = (put ps z' m t).pub := by
  induction ps generalizing s t with
  | nil => exact h
  | cons p ps ih => rw [put_cons, put_cons]; exact ih (by simp only [h])

/-- The public part of a share. -/
def common (s : Share) := (s.state.pub, s.tosses)

theorem common_update {h k : Hand} (e : common h.toShare = common k.toShare) (w w' v op) :
    common (h.update w v op) = common (k.update w' v op) := by
  obtain ⟨a, b⟩ := Prod.mk.inj e
  cases op with
  | layer ps sh => exact Prod.ext (put_pub_congr a) b
  | input => exact Prod.ext rfl b
  | load => exact Prod.ext a rfl
  | toss => exact Prod.ext a (by simp only [common, Hand.update, b])
  | _ => exact e

/-- A step that leaves the wires alone. -/
def Quiet : Op → Prop | .input .. | .random .. | .layer .. => False | _ => True

theorem state_quiet (h : Hand) (w v) {op} (q : Quiet op) : (h.update w v op).state = h.state := by
  cases op <;> first | exact q.elim | rfl

end Faest.Rep3.Three.Val
