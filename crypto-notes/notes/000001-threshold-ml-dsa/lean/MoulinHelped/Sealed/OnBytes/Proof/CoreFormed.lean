import MoulinHelped.Sealed.OnBytes.Proof.CorePaired
import MoulinHelped.Proof.BytePack
/-! # The inputs of hashes were read from their bytes

Each input in the log is the reading of its bytes at the place where its party stood. So strings that are apart give inputs that are apart. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

/-- The hashes in a row, by party of s. -/
def spreadOn (s : Finset (Party G)) (row : List Dig) : Party G → Dig := only s fun j => row.getD ((s.sort (· ≤ ·)).idxOf j) 0
/-- The stream of the audit after d replies. -/
def auditOn (D : Form G V) (g : Fix G) (t : Task G) (d : ℕ) (rid : Dig) (c : Bytes) : Stream := if d = 2 then base g (.audit rid (D.wire.word t c)) else 0
variable (D) (g : Fix G) (K : Keys G) (recs : Shares G)
/-- The input is the reading of its bytes. -/
def Read (l : Seen G) : Hashed G ⊕ Party G × Source → Prop
  | .inr _ | .inl (.opening ..) | .inl (.deposit ..) => True
  | .inl (.rid t u) => D.wire.task (recs.map (·.2.1)) u.parts = some t ∧ u.of = only t.parties u.of ∧ u.row = (t.parties.sort (· ≤ ·)).map u.of
  | .inl (.view v r u) => ∃ t, (r = {} ∧ u.of = spreadOn t.parties u.row ∧ ∃ n, (.inl (.rid t n), v) ∈ l) ∨ ∃ x H, Tied l t x v H ∧
      u.of = spreadOn (taggers t (H.length + 1)) u.row ∧ D.wire.common t (H.length + 1) x.rid (auditOn D g t (H.length + 1) x.rid u.common) u.common = some r
  | .inl (.part h tags u) => (h = 0 ∧ tags = 0 ∧ u = ⟨none, none, u.i, []⟩) ∨ ∃ v t x H p, u.th = some v ∧ x.i = u.i ∧ Tied l t x v H ∧
      D.wire.own t (H.length + 1) u.i (lastEntry u.i (batchAt D g K recs t x H).2) p = some (h, tags) ∧
      (H = [] ∧ u.sum = none ∧ u.bytes = p ∨ H ≠ [] ∧ ∃ y : Bytes, y.length = 48 ∧ u.sum = some (block 48 y 0) ∧ u.bytes = p ++ y)
  | .inl (.next v r) => ∃ t x th H ts m v₀ rs, Tied l t x th H ∧ (.inl (.opening th false ts m), v₀) ∈ l ∧ Led l v₀ v rs ∧
      (rs.length < 2 ∧ r = {} ∨ 2 ≤ rs.length ∧ ∃ c : Bytes, r = { list := D.wire.unlisted t.afterCommit rs.length c, aux := c.map (·.val) })
  | .inl (.context v s k y z) => ∃ t x th H ts m v₀ Y a b₀ b, Tied l t x th H ∧ Admits x.i (mine recs x.i) t ∧ (.inl (.opening th true ts m), v₀) ∈ l ∧ Summed l v₀ v Y ∧
      ((batchAt D g K recs t x H).2.phases 0).map (armed g K t x.i x.rid) = some a ∧ a.transcript.task = t.afterCommit ∧ quickAt (ora g) a ts m Y = some b₀ ∧
      quickAt (ora g) a ts m (y :: Y) = some b ∧ s = stepOf b ∧ k = maskedOf a ∧ let n := sizeOf t ts (stepOf b₀)
      cut n y = y ∧ z.common = pack [(false, n.1), (true, n.2)] y
def Formed (l : Seen G) : Prop := ∀ a ∈ l, Read D g K recs l a.1
variable {D g K recs} {l l' : Seen G}
theorem Read.mono {x} (h : Read D g K recs l x) (u : l ⊆ l') : Read D g K recs l' x := by
  rcases x with (⟨t, n⟩ | ⟨v, r, n⟩ | _ | ⟨v, r⟩ | _ | ⟨v, s, k, y, z⟩ | ⟨a, b, n⟩) | _
  · exact h
  · obtain ⟨t, ⟨a, b, n, c⟩ | ⟨x, H, a, b⟩⟩ := h
    exacts [⟨t, .inl ⟨a, b, n, u c⟩⟩, ⟨t, .inr ⟨x, H, a.mono u, b⟩⟩]
  · trivial
  · obtain ⟨t, x, th, H, ts, m, v₀, rs, a, b, c, d⟩ := h
    exact ⟨t, x, th, H, ts, m, v₀, rs, a.mono u, u b, c.mono u, d⟩
  · trivial
  · obtain ⟨t, x, th, H, ts, m, v₀, Y, a, b₀, b, c₁, c₂, c₃, c₄, d⟩ := h
    exact ⟨t, x, th, H, ts, m, v₀, Y, a, b₀, b, c₁.mono u, c₂, u c₃, c₄.mono u, d⟩
  · exact h.imp_right fun ⟨v, t, x, H, p, a, b, c, d⟩ => ⟨v, t, x, H, p, a, b, c.mono u, d⟩
  · trivial
/-- Two inputs that were read from one string are equal, but for private parts at two places. -/
theorem Read.same (A : Apart l) {x y} (h : Read D g K recs l x) (h' : Read D g K recs l y) (e : x.map Hashed.raw id = y.map Hashed.raw id) :
    x = y ∨ ∃ h t u h' t' u', x = .inl (.part h t u) ∧ y = .inl (.part h' t' u') ∧ (u.th, u.i) ≠ (u'.th, u'.i) := by
  rcases x with x | x <;> rcases y with y | y
  rotate_left
  · cases e
  · cases e
  · exact .inl (congrArg Sum.inr (Sum.inr.inj e))
  replace e : x.raw = y.raw := Sum.inl.inj e
  cases x <;> cases y <;> try cases e
  · rename_i t u t' u'
    obtain ⟨of, parts, row⟩ := u; obtain ⟨of', parts', row'⟩ := u'
    obtain ⟨rfl, rfl⟩ := Raw.rid.inj e
    obtain ⟨a, b, c⟩ := h; obtain ⟨a', b', c'⟩ := h'
    cases a.symm.trans a'
    dsimp only at b b' c c'
    have : of = of' := by
      rw [b, b']; funext j; unfold only; split_ifs with m
      · exact List.map_inj_left.1 (c.symm.trans c') j ((mem_sort _).2 m)
      · rfl
    exact .inl (by rw [this])
  · rename_i v r u v' r' u'
    obtain ⟨of, cm, row⟩ := u; obtain ⟨of', cm', row'⟩ := u'
    obtain ⟨rfl, rfl, rfl⟩ := Raw.view.inj e
    obtain ⟨t, ⟨rfl, b, n, c⟩ | ⟨x, H, a, b, c⟩⟩ := h <;> obtain ⟨t', ⟨rfl, b', n', c'⟩ | ⟨x', H', a', b', c'⟩⟩ := h'
    · cases A.eq c c'; dsimp only at b b'; exact .inl (by rw [b, ← b'])
    · exact (a'.ne_rid A c).elim
    · exact (a.ne_rid A c').elim
    · obtain ⟨rfl, e₁, -, e₂⟩ := a.across A a'
      have len : H'.length = H.length := by simpa using (congrArg List.length e₂).symm
      rw [len, ← e₁] at c'; rw [len] at b'
      cases c.symm.trans c'; dsimp only at b b'; exact .inl (by rw [b, ← b'])
  · exact .inl rfl
  · rename_i v r v' r'
    obtain ⟨rfl, ea⟩ := Raw.next.inj e
    obtain ⟨t, x, th, H, ts, m, v₀, rs, a, b, c, d⟩ := h; obtain ⟨t', x', th', H', ts', m', v₀', rs', a', b', c', d'⟩ := h'
    obtain ⟨-, rfl, -, -, rfl⟩ := Led.unique A b b' c c'
    obtain ⟨rfl, -⟩ := a.across A a'
    obtain ⟨n, rfl⟩ | ⟨n, y, rfl⟩ := d <;> obtain ⟨n', rfl⟩ | ⟨n', y', rfl⟩ := d'
    · exact .inl rfl
    · omega
    · omega
    · obtain rfl : y = y' := List.map_injective_iff.2 Fin.val_injective ea
      exact .inl rfl
  · exact .inl rfl
  · obtain ⟨t, x, th, H, ts, m, v₀, Y, a, b₀, b, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, rfl, rfl, c₉, c⟩ := h
    obtain ⟨t', x', th', H', ts', m', v₀', Y', a', b₀', b', c₁', c₂', c₃', c₄', c₅', c₆', c₇', c₈', rfl, rfl, c₉', c'⟩ := h'
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := Summed.unique A c₃ c₃' c₄ c₄'
    obtain ⟨rfl, -, -, e⟩ := c₁.across A c₁'
    obtain ⟨d, u, rfl⟩ := Option.map_eq_some_iff.1 c₅
    obtain ⟨d', u', rfl⟩ := Option.map_eq_some_iff.1 c₅'
    have pl := ((abreast_at (D := D) (g := g) (K := K) c₂ c₂' H H' e).2 d u d' u').2
    have st {Y b b'} := quick_step (Y := Y) (b := b) (b' := b') (o := ora g) (ts := ts) (m := m) (c₆'.trans c₆.symm) pl
    rw [st c₇ c₇'] at c₉' c'
    have sp (n : ℕ × ℕ) : MoulinHelped.Form.span [(false, n.1), (true, n.2)] = n := by simp [MoulinHelped.Form.span, MoulinHelped.span]
    obtain rfl := Byte.pack_inj _ _ _ (by rw [sp]; exact c₉) (by rw [sp]; exact c₉') (c.symm.trans c')
    have pool {a : Phase G} {Y b} (h : quickAt (ora g) a ts m Y = some b) : ∃ p, a.result.join = some p := by
      induction Y generalizing b with
      | nil => exact let ⟨p, v, _⟩ := Option.bind_eq_some_iff.1 h; ⟨p, v⟩
      | cons y Y ih => exact let ⟨_, v, _⟩ := Option.bind_eq_some_iff.1 h; ih v
    obtain ⟨p, v⟩ := pool c₇; obtain ⟨p', v'⟩ := pool c₇'
    refine .inl ?_
    rw [st c₈ c₈', maskedOf, maskedOf, v, v', pl p v p' v']
  · rename_i a b u a' b' u'
    by_cases c : (u.th, u.i) = (u'.th, u'.i)
    swap; · exact .inr ⟨_, _, _, _, _, _, rfl, rfl, c⟩
    obtain ⟨sm, th, i, y⟩ := u; obtain ⟨sm', th', i', y'⟩ := u'
    cases c; cases Raw.part.inj e
    obtain ⟨rfl, rfl, u⟩ | ⟨v, t, x, H, p, u₁, u₂, u₃, u₄, u₅⟩ := h <;> obtain ⟨rfl, rfl, u'⟩ | ⟨v', t', x', H', p', u₁', u₂', u₃', u₄', u₅'⟩ := h'
    · exact .inl (by rw [u, u'])
    · cases u; cases u₁'
    · cases u'; cases u₁
    dsimp only at u₁ u₁' u₂ u₂' u₄ u₄' u₅ u₅'
    cases u₁.symm.trans u₁'
    obtain ⟨rfl, rfl, rfl⟩ := u₃.same A u₃' (u₂.trans u₂'.symm)
    obtain ⟨n, rfl, rfl⟩ | ⟨n, z, z₁, rfl, rfl⟩ := u₅ <;> obtain ⟨n', s', q⟩ | ⟨n', z', z₁', s', q⟩ := u₅'
    · subst s' q; cases u₄.symm.trans u₄'; exact .inl rfl
    · exact (n' n).elim
    · exact (n n').elim
    · obtain ⟨rfl, rfl⟩ := List.append_inj' q (z₁.trans z₁'.symm)
      subst s'; cases u₄.symm.trans u₄'; exact .inl rfl
variable (D g K recs) in
/-- While the strings are apart, the inputs are apart and were read from them. -/
def Sane (l : Seen G) : Prop := RawApart l → Apart l ∧ Formed D g K recs l
theorem Sane.cons {x v} (h : Sane D g K recs l) (r : Apart l → Read D g K recs l x) : Sane D g K recs ((x, v) :: l) := fun R => by
  have sub : l ⊆ (x, v) :: l := List.subset_cons_self ..
  obtain ⟨A, F⟩ := h (R.mono sub)
  refine ⟨fun a ma b mb e => ?_, fun a ma => (List.mem_cons.1 ma).elim (fun e => by rw [e]; exact (r A).mono sub) fun m => (F a m).mono sub⟩
  have rd {a} (m : a ∈ (x, v) :: l) : Read D g K recs l a.1 := (List.mem_cons.1 m).elim (fun e => by rw [e]; exact r A) (F a)
  exact (rd ma).same A (rd mb) (R a ma b mb e)
end MoulinHelped.Sealed.OnBytes.Core
