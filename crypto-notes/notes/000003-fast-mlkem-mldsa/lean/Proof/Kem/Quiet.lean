import Proof.Kem.RulesSound
import Proof.Top.Marks
/-! # Leakage of the top level of ML-KEM -/
namespace PQ.Top

def Num.atoms (n : Num) : List Nat := n.ghost.toList

theorem Num.val_same {n : Num} {τ υ : List Bytes} (h : ∀ a ∈ n.atoms, τ.getD a [] = υ.getD a []) : n.val τ = n.val υ := by
  obtain ⟨_ | g, c⟩ := n
  · rfl
  · have := h g (by simp [atoms]); simp only [Num.val]; simp_all

end PQ.Top

namespace PQ.Kem
open Top Isa.Sym Spec Spec.Kem Spec.Keccak

variable {T : Target} {π π' : Perm} {O : List Nat}

noncomputable abbrev semAt (_ : Perm) (T : Target) : Sem N := (sem T).sponge

/-- The states that follow atom k. -/
def later (_ : Perm) (τ : List Bytes) (k n : Nat) : Keccak.State := Nat.repeat permute n (lanes (τ.getD k []))

/-- The atoms `O` are states of public hashes. No other state is public. -/
def deps (O : List Nat) : Deps N where
  made
    | .inl (.after k n) | .inr (.count k n) => if O.contains k then some ([], n.atoms) else none
    | _ => none
  holds
    | .inr (.small x) => some ([x], [])
    | _ => none

def Alike (π π' : Perm) (O : List Nat) (τ υ : List Bytes) : Prop :=
  ∀ k ∈ O, k < τ.length ∧ k < υ.length ∧ later π τ k = later π' υ k

theorem Alike.grows {τ υ ρ ε} (h : Alike π π' O τ υ) : Alike π π' O (τ ++ ρ) (υ ++ ε) := fun k hk =>
  have ⟨a, b, c⟩ := h k hk
  ⟨by simp; omega, by simp; omega, funext fun n => by simpa only [later, getD_old a, getD_old b] using congrFun c n⟩

theorem deps_ok : (deps O).Ok (semAt π T) (semAt π' T) (Alike π π' O) where
  made {n x τ υ a b} e h g s1 s2 := by
    match n, e with
    | .inl (.after k n), e =>
      obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
      cases e
      rw [show a = stateBytes (later π τ k _) from s1, show b = stateBytes (later π' υ k _) from s2, (h k (by simpa using c)).2.2, Num.val_same g.2]
    | .inr (.count k n), e =>
      obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
      cases e
      have : @stream π τ k = @stream π' υ k := funext fun i => congrArg (byte · _) (congrFun (h k (by simpa using c)).2.2 _)
      rw [show a = _ from s1, show b = _ from s2, this, Num.val_same g.2]
  holds {n x τ υ} e _ g := by
    match n, e with
    | .inr (.small x), e => cases e; show (∀ v ∈ _, _) ↔ ∀ v ∈ _, _; rw [g.1 x (by simp)]

theorem counted {table} : Counted (rules T table) fun Y => ∃ π, Y = semAt π T := by
  intro S init S' φ l e
  simp only [rules, enter, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨⟨k, n⟩, _, ⟨a, p, c⟩, e2, z, e3, rfl, rfl, rfl⟩ := e
  refine ⟨n, 1, fun Y y {τ v} h m => ?_⟩
  obtain ⟨π, rfl⟩ := y
  obtain ⟨lk, sa, sp, sc⟩ := three_ok h e2
  have at' : ∀ t b j, (τ ++ head τ k t b).getD (τ.length + j) [] = (head τ k t b).getD j [] := fun t b j => by
    simp [List.getElem?_append_right]
  have hn := h.n
  dsimp only at *
  refine ⟨fun w t => ∃ b, Begins b (firsts (stream τ k) (t + 1)) ∧
    Mts (τ ++ head τ k t b) (init.map (rename a p c (S.n + 1))) w, ⟨_, sp, Mts.image (fun l b m => ?_) m⟩, ?_⟩
  · exact rename_ok m (by simp [head, hn]) (by rw [hn, at', sa]; rfl) (by rw [hn, Nat.add_assoc, at']; rfl) (by rw [hn, Nat.add_assoc, at', sc]; rfl)
  rintro w t ⟨b, sb, mw⟩
  have val : ∀ c ρ, Num.val (τ ++ List.replicate t 0 :: ρ) ⟨some S.n, c⟩ = c + t := fun c ρ => by simp [Num.val, hn]
  refine ⟨(head τ k t b).tail, ?_, mw, fun S'' u ρ' w' e h'' mu => ?_⟩
  · have h1 := h.push (e := ⟨.free, none⟩) (x := List.replicate t 0) ⟨rfl, trivial, nofun⟩
    have h2 := h1.push (e := ⟨.ext (.inl (.after k ⟨some S.n, 0⟩)), none⟩) (x := stateBytes (Nat.repeat permute t (lanes (τ.getD k []))))
      ⟨by simp [Node.below, Sem.sponge, KN.below, Num.below, hn]; omega, by
        show _ = stateBytes (KN.val _ _); rw [KN.val, val, getD_old lk, Nat.zero_add], nofun⟩
    rw [List.append_assoc] at h2
    have h3 := h2.push (entry_ok (x := .begun k ⟨some S.n, 1⟩) (b := b) (by simp [KX.below, Num.below, hn]; omega) (by
      show Begins _ _; rw [List.cons_append, val, stream_mono lk, Nat.add_comm]; exact sb))
    rw [List.append_assoc] at h3
    have h4 := h3.push (entry_ok (x := .count k ⟨some S.n, 1⟩) (b := word (firsts (stream τ k) (t + 1)).length)
      (by simp [KX.below, Num.below, hn]; omega) (by show _ = _; rw [List.cons_append, List.cons_append, val, stream_mono lk, Nat.add_comm]))
    rwa [List.append_assoc] at h4
  · change Ok T (τ ++ head τ k t b ++ ρ') S'' at h''
    change Mts (τ ++ head τ k t b ++ ρ') u w' at mu
    simp only [rules, again, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at e
    obtain ⟨kn, ⟨a', p', c'⟩, e4, cov⟩ := e
    obtain ⟨_, ta, tp, tc⟩ := three_ok h'' e4
    have big : τ ++ head τ k t b ++ ρ' = τ ++ List.replicate t 0 :: ((head τ k t b).tail ++ ρ') := by simp [head]
    have v1 : Num.val (τ ++ head τ k t b ++ ρ') ⟨some S.n, 1⟩ = t + 1 := by rw [big, val, Nat.add_comm]
    have st : stream (τ ++ head τ k t b ++ ρ') k = stream τ k := by rw [List.append_assoc, stream_mono lk]
    rw [v1, st] at tp tc
    rw [v1, List.append_assoc, getD_old lk, ← List.append_assoc] at ta
    refine ⟨_, tp, allCover_ok (fun l b m => ?_) cov mu⟩
    · exact rename_ok m (by simp [head, hn]) (by rw [hn, at', ta]; rfl) (by rw [hn, Nat.add_assoc, at']; rfl) (by rw [hn, Nat.add_assoc, at', tc]; rfl)

def shows (O : List Nat) (table : List Nat → Option Call) (tag : List Nat) (a : List Arg) (S : State) (D : List Seg) : Bool :=
  match table tag with
  | some (.sample _) => (deps O).arg S D a[1]?
  | some _ => true
  | none => false

theorem open_ok {table : List Nat → Option Call} {M : Perm → List Nat → Meaning} {sig}
    (hM : ∀ tag c, table tag = some c → ∃ s, ∀ π : Perm, M π tag = c.meaning T s) (hs : ∀ π tag, (M π tag).sig.params = (sig tag).params) :
    ((deps O).open sig (shows O table)).Ok (rules T table) (semAt π T) (semAt π' T) (M π) (M π') (Alike π π' O) :=
  (deps O).open_ok deps_ok counted ⟨_, rfl⟩ ⟨_, rfl⟩ Alike.grows (fun _ => ⟨hs _ _, hs _ _⟩) fun {tag a S D τ υ i j} e h x y => by
    unfold shows at e
    cases c : table tag with
    | none => simp [c] at e
    | some k =>
      obtain ⟨s, hs⟩ := hM _ _ c
      rw [hs, hs]; rw [c] at e
      cases k with
      | sample b => exact congrArg ([·]) ((deps O).arg_ok deps_ok h e x y)
      | common x => clear c hs e; cases x <;> rfl
      | _ => rfl

end PQ.Kem
