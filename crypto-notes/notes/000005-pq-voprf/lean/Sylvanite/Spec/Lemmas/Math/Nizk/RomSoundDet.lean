import Sylvanite.Spec.Math.Nizk.RomSoundDet
/-!
Partial oracle tables: in an injective table an opening fixes the committed value, a fresh value keeps the commitments
at other roots, and an accepting run of the verifier yields openings.
-/
namespace Sylvanite.Nizk
variable {St Wit Coins Msg Part Leaf X D : Type}

/-- No two inputs in the table have the same value. -/
def HTab.Inj (H : HTab St Msg Leaf D) : Prop := ∀ q q' d, H q = some d → H q' = some d → q = q'

theorem committedIn_eq {H : HTab St Msg Leaf D} (hi : H.Inj) {logN rt i v}
    (h : Opened H logN rt i v) : committedIn H logN rt i = some v := by
  have hex : ∃ v, Opened H logN rt i v := ⟨v, h⟩
  rw [committedIn, dif_pos hex]
  obtain ⟨d, h1, h2⟩ := hex.choose_spec
  obtain ⟨d', h1', h2'⟩ := h
  rcases h2.eq_or_collision h2' with rfl | ⟨j, a, b, a', b', c, hne, e, e'⟩
  · have := hi _ _ _ h1 h1'
    injection this with _ e
    rw [e]
  · have := hi _ _ _ e e'
    injection this with _ e1 e2
    exact absurd (by rw [e1, e2]) hne

/-- `H'` is `H` with new entries whose value is `d`, and `d` occurs in no input of `H'`. -/
structure Grows (H H' : HTab St Msg Leaf D) (d : D) : Prop where
  old : ∀ q c, H q = some c → H' q = some c
  new : ∀ q c, H' q = some c → c ≠ d → H q = some c
  unused : ∀ q c, H' q = some c → d ∉ q.refs

namespace Grows
variable {H H' : HTab St Msg Leaf D} {d : D} (G : Grows H H' d)
include G

theorem path {i a r} (p : Merkle.Path (fun j a b => H' (.node j a b)) i a r) (hr : r ≠ d) :
    a ≠ d ∧ Merkle.Path (fun j a b => H (.node j a b)) i a r := by
  induction p with
  | top => exact ⟨hr, .top _⟩
  | left h1 h2 _ ih =>
    obtain ⟨a, b⟩ := ih hr
    have := G.unused _ _ h2
    simp only [HQ.refs, List.mem_cons, not_or] at this
    exact ⟨fun e => this.1 e.symm, .left h1 (G.new _ _ h2 a) b⟩
  | right h1 h2 _ ih =>
    obtain ⟨a, b⟩ := ih hr
    have := G.unused _ _ h2
    simp only [HQ.refs, List.mem_cons, not_or] at this
    exact ⟨fun e => this.2.1 e.symm, .right h1 (G.new _ _ h2 a) b⟩

theorem path_old {i a r} (p : Merkle.Path (fun j a b => H (.node j a b)) i a r) :
    Merkle.Path (fun j a b => H' (.node j a b)) i a r := by
  induction p with
  | top => exact .top _
  | left h1 h2 _ ih => exact .left h1 (G.old _ _ h2) ih
  | right h1 h2 _ ih => exact .right h1 (G.old _ _ h2) ih

theorem committed {logN rt} (hr : rt ≠ d) : committedIn H' logN rt = committedIn H logN rt := by
  have : Opened H' logN rt = Opened H logN rt := by
    funext i v
    refine propext ⟨fun ⟨c, h1, h2⟩ => ?_, fun ⟨c, h1, h2⟩ => ⟨c, G.old _ _ h1, G.path_old h2⟩⟩
    obtain ⟨a, b⟩ := G.path h2 hr
    exact ⟨c, G.new _ _ h1 a, b⟩
  funext i
  unfold committedIn
  rw [this]

end Grows

/-- What an accepting run of the verifier on partial tables shows. -/
theorem verify_opened [DecidableEq D] (P : Iop St Wit Coins Msg Part Leaf X)
    {H : HTab St Msg Leaf D} {Xt : XQ D → Option X} {st : St} {π : Proof Msg Part D}
    (hS : ∀ x S, P.pos x = some S → ∀ i ∈ S, i < 2 ^ P.logN)
    (e : P.verify (m := Option) ⟨H, Xt⟩ st π = some true) :
    ∃ h₀ h₁ h xs x S, H (.init st) = some h₀ ∧ H (.root h₀ π.rt) = some h₁ ∧
      Iop.replay (m := Option) ⟨H, Xt⟩ h₁ [] π.msgs = some (h, xs) ∧
      Xt (.query h π.nonce) = some x ∧ P.grind x = true ∧ P.pos x = some S ∧
      π.msgs.length = P.n ∧ P.check st π.msgs xs = true ∧
      ∀ i ∈ S, ∃ p, Opened H P.logN π.rt i (P.derive st π.msgs xs i p) := by
  simp only [Iop.verify, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨h₀, e0, h₁, e1, ⟨h, xs⟩, e2, x, e3, e⟩ := e
  cases hp : P.pos x with
  | none => simp [hp] at e
  | some S =>
    simp only [hp, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨op, e4, r, e5, ⟨⟨⟨a1, a2⟩, a3⟩, rfl⟩, a5⟩ := e
    refine ⟨h₀, h₁, h, xs, x, S, e0, e1, e2, e3, a3, hp, a1, a5, fun i hi => ?_⟩
    have key : ∀ (l : List (ℕ × Part)) (op : List (ℕ × D)),
        l.mapM (m := Option) (fun ip => (H (.leaf (2 ^ P.logN + ip.1)
          (P.derive st π.msgs xs ip.1 ip.2))).bind fun d => some (ip.1, d)) = some op →
        (∀ o ∈ op, ∃ ip ∈ l, o.1 = ip.1) ∧ ∀ ip ∈ l, ∃ d, (ip.1, d) ∈ op ∧
          H (.leaf (2 ^ P.logN + ip.1) (P.derive st π.msgs xs ip.1 ip.2)) = some d := by
      intro l
      induction l with
      | nil => intro op h; simp at h; simp [h]
      | cons a l ih =>
        intro op h
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨_, ⟨d, hd, rfl⟩, op', h', rfl⟩ := h
        obtain ⟨i1, i2⟩ := ih _ h'
        constructor
        · intro o ho
          rcases List.mem_cons.1 ho with rfl | ho
          · exact ⟨a, by simp, rfl⟩
          · obtain ⟨ip, h1, h2⟩ := i1 o ho
            exact ⟨ip, by simp [h1], h2⟩
        · intro ip hip
          rcases List.mem_cons.1 hip with rfl | hip
          · exact ⟨d, by simp, hd⟩
          · obtain ⟨d', h1, h2⟩ := i2 ip hip
            exact ⟨d', by simp [h1], h2⟩
    obtain ⟨k1, k2⟩ := key _ _ e4
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have hm : (S[j], π.parts[j]'(by omega)) ∈ S.zip π.parts :=
      List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩
    obtain ⟨d, hd, hd'⟩ := k2 _ hm
    refine ⟨_, d, hd', Merkle.root_path e5 (fun p hp' => ?_) _ hd⟩
    obtain ⟨ip, h1, h2⟩ := k1 p hp'
    rw [h2]
    exact hS x S hp _ (List.of_mem_zip h1).1

end Sylvanite.Nizk
