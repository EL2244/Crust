import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CorePlain
import MoulinHelped.Sealed.OnBytes.Keys.Proof.CorePaired
import MoulinHelped.Sealed.OnBytes.Proof.CoreRead
/-! # The inputs of hashes were read from their bytes

Each input in the log is the reading of its bytes at the place where its party stood. So strings that are apart give inputs that are apart. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (lockAt answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf quickAt stepOf quick_step abreast_two)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (spreadOn auditOn)
variable {w w' : Both W} {l l' : Seen G}

/-- The stream of the audit, which only batches read. -/
def auditAt (W : Wire G) (g : Fix G) (t : Task G) (d : ℕ) (rid : Dig) (c : Bytes) : Stream :=
  if isBatch t then auditOn (formOf W) (narrow g) t d rid c else 0
/-- The private part as party i reads it. An old party that has sent its term reads nothing. -/
def ownAt (W : Wire G) (t : Task G) (d : ℕ) (i : Party G) (e : Vals) (y : Bytes) : Option ((Bool → Party G → Vals) × (Party G → Mac)) :=
  if Departs i t ∧ 3 ≤ d then some (0, 0) else W.own t d i e y
/-- The row, by place among the parties s of the task t. -/
def spreadBy (t : Task G) (s : Finset (Party G)) (row : List Dig) : Party G → Dig := only s fun j => row.getD ((placed t (if isBatch t then s else everyone t)).idxOf j) 0
theorem spreadBy_batch {t : Task G} (b : isBatch t) (s row) : spreadBy t s row = spreadOn s row := by
  rw [spreadBy, if_pos b, placed_batch (by cases t <;> first | rfl | cases b)]; rfl
namespace Both
/-- The parts hold the hashes of the committees and name the task, whose key was stored on the hash that they name. -/
def Titled (w : Both W) (l : Seen G) (t : Task G) (parts : List Bytes) : Prop := (∃ ab, Admitted w.g t ab parts ∧ cohorts w.g t ab ⊆ l) ∧ ∃ name,
  W.shape parts t.committee (target t) = some (bare t, name) ∧ ∀ key ∈ keyIn t, ∃ j o v H x, name = List.ofFn v ∧ w.At j o v H ∧ w.wrote o H = some (key, x)
theorem Titled.eq (A : l.Apart) (sub : w.s.seen ⊆ l) {t t' parts} (h : w.Titled l t parts) (h' : w.Titled l t' parts) : t = t' := by
  obtain ⟨⟨ab, ad, m⟩, name, s, k⟩ := h; obtain ⟨⟨ab', ad', m'⟩, name', s', k'⟩ := h'
  have u := ad.lists m; have u' := ad'.lists m'; have a₂ := ad.2; have a₂' := ad'.2
  have e₁ := (Prod.mk.inj (u.1.unique A u'.1)).2
  have e₂ : target t = target t' := by
    cases t <;> cases t' <;> simp only [Bool.false_eq_true, if_true, if_false] at a₂ a₂' <;>
      first | exact e₁ | exact (a₂ a₂'.1).elim | exact (a₂' a₂.1).elim | exact (Prod.mk.inj ((u.2 rfl).unique A (u'.2 rfl))).2
  rw [← e₁, ← e₂, s] at s'
  obtain ⟨e₃, rfl⟩ := Prod.mk.inj (Option.some.inj s')
  have same {key key'} (c : key ∈ keyIn t) (c' : key' ∈ keyIn t') : key' = key := by
    obtain ⟨j, o, v, H, x, n, b, c⟩ := k key c; obtain ⟨j', o', v', H', x', n', b', c'⟩ := k' key' c'
    cases List.ofFn_injective (n.symm.trans n')
    obtain ⟨f₁, f₂, -, f₃, -⟩ := b.across (A.mono sub) b'
    have kb := (wrote_sent (W := W) b.2.2.1 b.mem c).1
    exact wrote_same kb b.2.2.1 b.mem f₁.symm f₂.symm (f₁ ▸ b'.mem) f₃.symm ((wrote_key kb).symm.trans c) ((wrote_key (f₁ ▸ kb)).symm.trans c')
  cases t <;> cases t' <;> simp only [bare, Task.batch.injEq, Task.reshare.injEq, Task.keygen.injEq, reduceCtorEq] at e₃
  · rw [e₃]
  · rw [e₃.1, e₃.2.2, same rfl rfl]
  · rw [e₃.1, e₃.2.2, same rfl rfl]
theorem Inv.record {m} (h : w.Inv m) {i} (hi : i ∉ G.corrupt) {name key y} (u : (name, key, y) ∈ (w.S.desk i).named) :
    ∃ j o v H x, name = List.ofFn v ∧ w.At j o v H ∧ w.wrote o H = some (key, x) := by
  obtain ⟨-, o, v, H, d, -, f, -, -, n⟩ := h.stores.made i hi _ u
  exact ⟨i, o, v, H, _, n, d, f⟩
variable (w) in
/-- The input is the reading of its bytes. -/
def Read (l : Seen G) : Hashed G ⊕ (Party G × Source) ⊕ Handed G ⊕ Bytes × ℕ → Prop
  | .inr (.inl _) | .inl (.opening ..) | .inl (.deposit ..) | .inr (.inr (.inr _)) => True
  | .inr (.inr (.inl c)) => ∃ cts, W.cts (bare c.t) c.i c.bytes = some cts ∧ c.of = only (mates c.i c.t) cts
  | .inl (.rid t u) => w.Titled l t u.parts ∧ u.of = only (everyone t) u.of ∧ u.row = (ChosenMoves.placed t (everyone t)).map u.of ∧ (everyone t).Nonempty
  | .inl (.view v r u) => (∃ t, r = {} ∧ u.of = spreadBy t (everyone t) u.row ∧ ∃ n, (.inl (.rid t n), v) ∈ l) ∨ ∃ j o H, w.At j o v H ∧
      u.of = spreadBy o.t (tagging o.t (H.length + 1)) u.row ∧ (W.common o.t (H.length + 1) o.x.rid (auditAt W w.g o.t (H.length + 1) o.x.rid u.common) u.common).getD {} = r
  | .inl (.part h tags u) => (h = 0 ∧ tags = 0 ∧ u = ⟨none, none, u.i, []⟩) ∨ ∃ v o H p, u.th = some v ∧ w.At u.i o v H ∧
      ownAt W o.t (H.length + 1) u.i (lastEntry u.i (w.A o H).2) p = some (h, tags) ∧
      (H = [] ∧ u.sum = none ∧ u.bytes = p ∨ H ≠ [] ∧ ∃ y : Bytes, y.length = 48 ∧ u.sum = some (block 48 y 0) ∧ u.bytes = p ++ y)
  | .inl (.next v r) => ∃ j o th H ts m v₀ rs, w.At j o th H ∧ (.inl (.opening th false ts m), v₀) ∈ l ∧ Led l v₀ v rs ∧
      (rs.length < 2 ∧ r = {} ∨ 2 ≤ rs.length ∧ ∃ c : Bytes, r = { list := W.unlisted o.t.afterCommit rs.length c, aux := c.map (·.val) })
  | .inl (.context v s k y z) => ∃ j o th H ts m v₀ Y a b₀ b, w.At j o th H ∧ isBatch o.t ∧ (.inl (.opening th true ts m), v₀) ∈ l ∧ Summed l v₀ v Y ∧
      ((w.A o H).2.phases 0).map (armed w.g w.K o) = some a ∧ a.transcript.task = o.t.afterCommit ∧ w.Q a ts m Y = some b₀ ∧
      w.Q a ts m (y :: Y) = some b ∧ s = stepOf b ∧ k = maskedOf a ∧ let n := sizeOf o.t ts (stepOf b₀)
      cut n y = y ∧ z.common = pack [(false, n.1), (true, n.2)] y
/-- Each party stands in w' where it stood in w. -/
structure Onto (w w' : Both W) : Prop where
  (g : w'.g = w.g) (K : w'.K = w.K) (at' : ∀ j o v H, w.At j o v H → w'.At j o v H)
theorem Onto.refl : Onto w w := ⟨rfl, rfl, fun _ _ _ _ => id⟩
theorem Titled.mono {t parts} (h : w.Titled l t parts) (u : l ⊆ l') (V : Onto w w') : w'.Titled l' t parts :=
  let ⟨⟨ab, a, b⟩, name, c, d⟩ := h; ⟨⟨ab, V.g ▸ a, V.g ▸ fun _ m => u (b m)⟩, name, c, fun key k => let ⟨j, o, v, H, x, e, f, g⟩ := d key k
    ⟨j, o, v, H, x, e, V.at' _ _ _ _ f, (by rw [Both.wrote, V.g, V.K] : w'.wrote o H = w.wrote o H).trans g⟩⟩
theorem Read.mono {x} (h : w.Read l x) (u : l ⊆ l') (V : Onto w w') : w'.Read l' x := by
  have eA (o H) : w'.A o H = w.A o H := by rw [Both.A, V.g, V.K]
  rcases x with (⟨t, n⟩ | ⟨v, r, n⟩ | _ | ⟨v, r⟩ | _ | ⟨v, s, k, y, z⟩ | ⟨a, b, n⟩) | _ | _ | _
  · exact ⟨h.1.mono u V, h.2⟩
  · exact h.imp (fun ⟨t, a, b, n, c⟩ => ⟨t, a, b, n, u c⟩) fun ⟨j, o, H, a, b, c⟩ => ⟨j, o, H, V.at' _ _ _ _ a, b, V.g ▸ c⟩
  · trivial
  · obtain ⟨j, o, th, H, ts, m, v₀, rs, a, b, c, d⟩ := h
    exact ⟨j, o, th, H, ts, m, v₀, rs, V.at' _ _ _ _ a, u b, c.mono u, d⟩
  · trivial
  · obtain ⟨j, o, th, H, ts, m, v₀, Y, a, b₀, b, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, d⟩ := h
    exact ⟨j, o, th, H, ts, m, v₀, Y, a, b₀, b, V.at' _ _ _ _ c₁, c₂, u c₃, c₄.mono u, by rw [eA, V.g, V.K]; exact c₅, c₆,
      by rw [Both.Q, V.g]; exact c₇, by rw [Both.Q, V.g]; exact c₈, d⟩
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
    obtain ⟨a, b, c, -⟩ := h; obtain ⟨a', b', c', -⟩ := h'
    cases a.eq A sub a'
    dsimp only at b b' c c'
    have : of = of' := by
      rw [b, b']; funext j; unfold only; split_ifs with m
      · exact List.map_inj_left.1 (c.symm.trans c') j (mem_placed.2 m)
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
  · exact .inl rfl
  · obtain ⟨j, o, th, H, ts, m, v₀, Y, a, b₀, b, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, rfl, rfl, c₉, c⟩ := h
    obtain ⟨j', o', th', H', ts', m', v₀', Y', a', b₀', b', c₁', c₂', c₃', c₄', c₅', c₆', c₇', c₈', rfl, rfl, c₉', c'⟩ := h'
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := Summed.unique A c₃ c₃' c₄ c₄'
    obtain ⟨et, -, -, e, -⟩ := c₁.across A₀ c₁'
    obtain ⟨d, u, rfl⟩ := Option.map_eq_some_iff.1 c₅
    obtain ⟨d', u', rfl⟩ := Option.map_eq_some_iff.1 c₅'
    rw [Both.A, run_batch c₂] at u; rw [Both.A, run_batch c₂', ← et] at u'
    have ad := admits c₂ c₁.2.2.1 c₁.mem; have ad' := admits c₂' c₁'.2.2.1 c₁'.mem
    rw [← et] at ad' c₆' c₉' c'
    have pl := ((abreast_two (D := formOf W) ad ad' (flat H) (flat H') (flat_fst.trans (e.trans flat_fst.symm))).2 d u d' u').2
    have st {Y b b'} := quick_step (Y := Y) (b := b) (b' := b') (o := ora w.g) (ts := ts) (m := m) (c₆'.trans c₆.symm) pl
    rw [st c₇ c₇'] at c₉' c'
    have sp (n : ℕ × ℕ) : MoulinHelped.Form.span [(false, n.1), (true, n.2)] = n := by simp [MoulinHelped.Form.span, MoulinHelped.span]
    obtain rfl := Byte.pack_inj _ _ _ (by rw [sp]; exact c₉) (by rw [sp]; exact c₉') (c.symm.trans c')
    have pool {a : Phase G} {Y b} (h : quickAt (ora w.g) a ts m Y = some b) : ∃ p, a.result.join = some p := by
      induction Y generalizing b with
      | nil => exact let ⟨p, v, _⟩ := Option.bind_eq_some_iff.1 h; ⟨p, v⟩
      | cons y Y ih => exact let ⟨_, v, _⟩ := Option.bind_eq_some_iff.1 h; ih v
    obtain ⟨p, v⟩ := pool c₇; obtain ⟨p', v'⟩ := pool c₇'
    refine .inl ?_
    rw [st c₈ c₈', maskedOf, OnBytes.Core.maskedOf, OnBytes.Core.maskedOf, v, v', pl p v p' v']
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
/-- The parts of each process name its task, and each share that was stored is kept under its name. -/
def Shelved : Prop := (∀ i ∉ G.corrupt, ∀ p a, (w.S.desk i).procs p = some a → w.Titled w.s.seen a.proc.t a.proc.parts) ∧
  ∀ j run x y notes, .step j run x y notes ∈ w.S.log.events → j ∉ G.corrupt ∧ ∀ key ∈ y.stored, ∃ z, (y.name, key, z) ∈ (w.S.desk j).named
variable (w) in
/-- The inputs of hashes are apart and were read from their bytes, and no ciphertext came early. -/
def Fine : Prop := w.s.Good ∧ (∀ a ∈ w.s.seen, w.Read w.s.seen a.1) ∧ w.Shelved
variable (w) in
/-- If no string has collided, the budget and the caps hold and each input came as bytes, the books say the same word and the relation holds again. -/
def StepsFed (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Order G) (m : ℕ) : Prop :=
  (w.left i x).2.Apart → Budget (w.seats i run x).log → Capped (w.seats i run x).log →
    ∀ r ∈ (acts w.g (stepping i x) w.B w.σ).support, r.1.1 = (w.left i x).1.1 ∧ ∃ fedX opened fedY told,
    let w' : Both W := ⟨w.g, w.seats i run x, (w.left i x).2, { r.1.2 with log := w.B.log.add (.step i run x (w.left i x).1.1 []) }, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2,
      fedX, opened, fedY, told⟩
    w'.Inv m ∧ w'.Fine
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
