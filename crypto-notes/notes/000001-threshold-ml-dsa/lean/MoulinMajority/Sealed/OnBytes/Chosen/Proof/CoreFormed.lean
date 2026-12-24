import MoulinMajority.Sealed.OnBytes.Chosen.Proof.CoreInner
import MoulinMajority.Sealed.OnBytes.Proof.CoreRead
/-! # The inputs of hashes were read from their bytes

Each input in the log is the reading of its bytes at the place where its party stood. So strings that are apart give inputs that are apart. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (lockAt answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Sealed.OnBytes.Core (spreadOn auditOn)
variable {w w' : Both W} {l l' : Seen G}

/-- The stream of the audit, which only batches read. -/
def auditAt (W : Wire G) (g : Fix G) (t : Task G) (d : ℕ) (rid : Dig) (c : Bytes) : Stream :=
  if isBatch t then auditOn (formOf W) (narrow g) t d rid c else 0
namespace Both
/-- The parts name a key generation, or a batch on the key that was stored on the hash that they name. -/
def Titled (w : Both W) (t : Task G) (parts : List Bytes) : Prop := (∃ ρ name, t = .keygen ρ ∧ W.shape parts = some (.keygen ρ, name)) ∨
  ∃ S key K k₀ j o v H x, t = .batch S key K ∧ W.shape parts = some (.batch S k₀ K, List.ofFn v) ∧ w.At j o v H ∧ w.wrote o H = some (key, x)
theorem Titled.eq (A : w.s.seen.Apart) {t t' parts} (h : w.Titled t parts) (h' : w.Titled t' parts) : t = t' := by
  obtain ⟨_, _, rfl, a⟩ | ⟨S, key, K, k₀, j, o, v, H, x, rfl, a, b, c⟩ := h <;> obtain ⟨_, _, rfl, a'⟩ | ⟨S', key', K', k₀', j', o', v', H', x', rfl, a', b', c'⟩ := h' <;>
    have e := Option.some.inj (a.symm.trans a')
  · cases e; rfl
  · cases e
  · cases e
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  cases e₁; cases List.ofFn_injective e₂
  obtain ⟨f₁, f₂, -, f₃, -⟩ := b.across A b'
  have kb := (wrote_sent (W := W) b.2.2.1 b.mem c).1
  have := wrote_same kb b.2.2.1 b.mem f₁.symm f₂.symm (f₁ ▸ b'.mem) f₃.symm ((wrote_key kb).symm.trans c) ((wrote_key (f₁ ▸ kb)).symm.trans c')
  cases (show key' = key from this); rfl
theorem Inv.titled {m} (h : w.Inv m) {i} (hi : i ∉ G.corrupt) {t parts y} (e : heldIn W (w.S.desk i).named t parts = some y) : w.Titled t parts := by
  obtain ⟨ρ, name, a, b, -⟩ | ⟨S, key, K, k₀, name, a, b, c⟩ := heldIn_cases e
  · exact .inl ⟨ρ, name, a, b⟩
  obtain ⟨p, q, u, -⟩ := List.lookup_eq_some_iff.1 c
  obtain ⟨-, o, v, H, d, -, f, -, -, n⟩ := h.stores.made i hi (name, key, y) (by rw [u]; simp)
  exact .inr ⟨S, key, K, k₀, i, o, v, H, _, a, (show name = _ from n) ▸ b, d, f⟩
variable (w) in
/-- The input is the reading of its bytes. -/
def Read (l : Seen G) : Hashed G ⊕ (Party G × Source) ⊕ Handed G ⊕ Bytes → Prop
  | .inr (.inl _) | .inl (.opening ..) | .inr (.inr (.inr _)) => True
  | .inr (.inr (.inl c)) => ∃ cts, W.cts c.t c.i c.bytes = some cts ∧ c.of = only (mates c.i c.t) cts
  | .inl (.rid t u) => w.Titled t u.parts ∧ u.of = only (everyone t) u.of ∧ u.row = ((everyone t).sort (· ≤ ·)).map u.of
  | .inl (.view v r u) => (∃ t, r = {} ∧ u.of = spreadOn (everyone t) u.row ∧ ∃ n, (.inl (.rid t n), v) ∈ l) ∨ ∃ j o H, w.At j o v H ∧
      u.of = spreadOn (tagging o.t (H.length + 1)) u.row ∧ W.common o.t (H.length + 1) o.x.rid (auditAt W w.g o.t (H.length + 1) o.x.rid u.common) u.common = some r
  | .inl (.part h tags u) => (h = 0 ∧ tags = 0 ∧ u = ⟨none, none, u.i, []⟩) ∨ ∃ v o H p, u.th = some v ∧ w.At u.i o v H ∧
      W.own o.t (H.length + 1) u.i (lastEntry u.i (w.A o H).2) p = some (h, tags) ∧
      (H = [] ∧ u.sum = none ∧ u.bytes = p ∨ H ≠ [] ∧ ∃ y : Bytes, y.length = 48 ∧ u.sum = some (block 48 y 0) ∧ u.bytes = p ++ y)
  | .inl (.next v r) => ∃ j o th H ts m v₀ rs, w.At j o th H ∧ (.inl (.opening th ts m), v₀) ∈ l ∧ Led l v₀ v rs ∧
      (rs.length < 2 ∧ r = {} ∨ 2 ≤ rs.length ∧ ∃ c : Bytes, r = { list := W.unlisted o.t.afterCommit rs.length c, aux := c.map (·.val) })
/-- Each party stands in w' where it stood in w. -/
structure Onto (w w' : Both W) : Prop where
  (g : w'.g = w.g) (K : w'.K = w.K) (at' : ∀ j o v H, w.At j o v H → w'.At j o v H)
theorem Onto.refl : Onto w w := ⟨rfl, rfl, fun _ _ _ _ => id⟩
theorem Read.mono {x} (h : w.Read l x) (u : l ⊆ l') (V : Onto w w') : w'.Read l' x := by
  have eA (o H) : w'.A o H = w.A o H := by rw [Both.A, V.g, V.K]
  have eW (o H) : w'.wrote o H = w.wrote o H := by rw [Both.wrote, V.g, V.K]
  rcases x with (⟨t, n⟩ | ⟨v, r, n⟩ | _ | ⟨v, r⟩ | ⟨a, b, n⟩) | _ | _ | _
  · exact ⟨h.1.imp_right fun ⟨S, key, K, k₀, j, o, v, H, x, a, b, c, d⟩ => ⟨S, key, K, k₀, j, o, v, H, x, a, b, V.at' _ _ _ _ c, (eW o H).trans d⟩, h.2⟩
  · exact h.imp (fun ⟨t, a, b, n, c⟩ => ⟨t, a, b, n, u c⟩) fun ⟨j, o, H, a, b, c⟩ => ⟨j, o, H, V.at' _ _ _ _ a, b, V.g ▸ c⟩
  · trivial
  · obtain ⟨j, o, th, H, ts, m, v₀, rs, a, b, c, d⟩ := h
    exact ⟨j, o, th, H, ts, m, v₀, rs, V.at' _ _ _ _ a, u b, c.mono u, d⟩
  · exact h.imp_right fun ⟨v, o, H, p, a, b, c, d⟩ => ⟨v, o, H, p, a, V.at' _ _ _ _ b, eA o H ▸ c, d⟩
  · trivial
  · exact h
  · trivial
/-- Two inputs that were read from one string are equal, but for private parts at two places. -/
theorem Read.same (A : l.Apart) (sub : w.s.seen ⊆ l) (T : True' w.g w.s.seen w.s.sends) {x y} (h : w.Read l x) (h' : w.Read l y) (e : rawOf x = rawOf y) :
    x = y ∨ ∃ p ∈ placeOf x, ∃ p' ∈ placeOf y, p ≠ p' := by
  have A₀ := A.mono sub
  have rid {j o v H t n} (a : w.At j o v H) (c : (.inl (.rid t n), v) ∈ l) : False := let ⟨_, _, u⟩ := a.2.2.2.2.1; (u.mono sub fun _ => id).ne_rid A c
  rcases x with x | x | x | x <;> rcases y with y | y | y | y
  rotate_left
  · cases e
  · cases x <;> try cases e
    exact .inr ⟨_, rfl, _, rfl, nofun⟩
  · cases e
  · cases e
  · exact .inl (by cases e; rfl)
  · cases e
  · cases e
  · cases y <;> try cases e
    exact .inr ⟨_, rfl, _, rfl, nofun⟩
  · cases e
  · by_cases c : (x.i, x.t) = (y.i, y.t)
    swap; · exact .inr ⟨_, rfl, _, rfl, fun u => c (Sum.inr.inj u)⟩
    obtain ⟨of, i, t, b⟩ := x; obtain ⟨of', i', t', b'⟩ := y
    cases c; cases e
    obtain ⟨_, a, u⟩ := h; obtain ⟨_, a', u'⟩ := h'
    cases a.symm.trans a'; cases (show of = of' from u.trans u'.symm); exact .inl rfl
  · cases e
  · cases e
  · cases e
  · cases e
  · exact .inl (by cases e; rfl)
  replace e : x.raw = y.raw := Sum.inl.inj e
  cases x <;> cases y <;> try cases e
  · rename_i t u t' u'
    obtain ⟨of, parts, row⟩ := u; obtain ⟨of', parts', row'⟩ := u'
    obtain ⟨rfl, rfl⟩ := Raw.rid.inj e
    obtain ⟨a, b, c⟩ := h; obtain ⟨a', b', c'⟩ := h'
    cases a.eq A₀ a'
    dsimp only at b b' c c'
    have : of = of' := by
      rw [b, b']; funext j; unfold only; split_ifs with m
      · exact List.map_inj_left.1 (c.symm.trans c') j ((mem_sort _).2 m)
      · rfl
    exact .inl (by rw [this])
  · rename_i v r u v' r' u'
    obtain ⟨of, cm, row⟩ := u; obtain ⟨of', cm', row'⟩ := u'
    obtain ⟨rfl, rfl, rfl⟩ := Raw.view.inj e
    obtain ⟨t, rfl, b, n, c⟩ | ⟨j, o, H, a, b, c⟩ := h <;> obtain ⟨t', rfl, b', n', c'⟩ | ⟨j', o', H', a', b', c'⟩ := h'
    · cases A.eq c c'; dsimp only at b b'; exact .inl (by rw [b, ← b'])
    · exact (rid a' c).elim
    · exact (rid a c').elim
    · obtain ⟨e₀, e₁, -, -, len, -⟩ := a.across A₀ a'
      rw [← len, ← e₁, ← e₀] at c'; rw [← len, ← e₀] at b'
      cases c.symm.trans c'; dsimp only at b b'; exact .inl (by rw [b, ← b'])
  · exact .inl rfl
  · rename_i v r v' r'
    obtain ⟨rfl, ea⟩ := Raw.next.inj e
    obtain ⟨j, o, th, H, ts, m, v₀, rs, a, b, c, d⟩ := h; obtain ⟨j', o', th', H', ts', m', v₀', rs', a', b', c', d'⟩ := h'
    obtain ⟨-, rfl, -, -, rfl⟩ := Led.unique A b b' c c'
    rw [← (a.across A₀ a').1] at d'
    obtain ⟨n, rfl⟩ | ⟨n, y, rfl⟩ := d <;> obtain ⟨n', rfl⟩ | ⟨n', y', rfl⟩ := d'
    · exact .inl rfl
    · omega
    · omega
    · obtain rfl : y = y' := List.map_injective_iff.2 Fin.val_injective ea
      exact .inl rfl
  · rename_i a b u a' b' u'
    by_cases c : (u.th, u.i) = (u'.th, u'.i)
    swap; · exact .inr ⟨_, rfl, _, rfl, fun v => c (Sum.inl.inj v)⟩
    obtain ⟨sm, th, i, y⟩ := u; obtain ⟨sm', th', i', y'⟩ := u'
    cases c; cases Raw.part.inj e
    obtain ⟨rfl, rfl, u⟩ | ⟨v, o, H, p, u₁, u₃, u₄, u₅⟩ := h <;> obtain ⟨rfl, rfl, u'⟩ | ⟨v', o', H', p', u₁', u₃', u₄', u₅'⟩ := h'
    · exact .inl (by rw [u, u'])
    · cases u; cases u₁'
    · cases u'; cases u₁
    dsimp only at u₁ u₁' u₃ u₃' u₄ u₄' u₅ u₅'
    cases u₁.symm.trans u₁'
    obtain ⟨rfl, rfl⟩ := u₃.same A₀ T u₃'
    obtain ⟨n, rfl, rfl⟩ | ⟨n, z, z₁, rfl, rfl⟩ := u₅ <;> obtain ⟨n', s', q⟩ | ⟨n', z', z₁', s', q⟩ := u₅'
    · subst s' q; cases u₄.symm.trans u₄'; exact .inl rfl
    · exact (n' n).elim
    · exact (n n').elim
    · obtain ⟨rfl, rfl⟩ := List.append_inj' q (z₁.trans z₁'.symm)
      subst s'; cases u₄.symm.trans u₄'; exact .inl rfl
variable (w) in
/-- While the strings are apart, the inputs are apart and were read from them. -/
def Sane (l : Seen G) : Prop := w.s.seen ⊆ l ∧ (RawApart l → l.Apart ∧ ∀ a ∈ l, w.Read l a.1)
theorem Sane.cons (T : True' w.g w.s.seen w.s.sends) {x v} (h : w.Sane l) (r : w.Read l x) : w.Sane ((x, v) :: l) := by
  have sub : l ⊆ (x, v) :: l := List.subset_cons_self ..
  refine ⟨fun _ u => sub (h.1 u), fun R => ?_⟩
  obtain ⟨A, F⟩ := h.2 (R.mono sub)
  refine ⟨fun a ma b mb e => ?_, fun a ma => (List.mem_cons.1 ma).elim (fun e => by rw [e]; exact r.mono sub .refl) fun m => (F a m).mono sub .refl⟩
  have rd {a} (m : a ∈ (x, v) :: l) : w.Read l a.1 := (List.mem_cons.1 m).elim (fun e => by rw [e]; exact r) (F a)
  exact (rd ma).same A h.1 T (rd mb) (R a ma b mb e)
variable (w) in
/-- The inputs of hashes are apart and were read from their bytes, and no ciphertext came early. -/
def Fine : Prop := w.s.Good ∧ ∀ a ∈ w.s.seen, w.Read w.s.seen a.1
variable (w) in
/-- If no string has collided, the budget and the caps hold and each input came as bytes, the books say the same word and the relation holds again. -/
def StepsFed (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Order G) (m : ℕ) : Prop :=
  (w.left i x).2.Apart → Budget (w.seats i run x).log → Capped (w.seats i run x).log → ∃ B d z u used fedX opened,
    acts w.g (stepping i x) w.B w.σ = .pure (((w.left i x).1.1, B), d, z, u, used) ∧
    let w' : Both W := ⟨w.g, w.seats i run x, (w.left i x).2, { B with log := w.B.log.add (.step i run x (w.left i x).1.1 []) }, d, z, u, used, fedX, opened⟩
    w'.Inv m ∧ w'.Fine
end Both
end MoulinMajority.Sealed.OnBytes.Chosen.Core
