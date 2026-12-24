import MoulinMajority.Sealed.Adaptive.Moves.Proof.CorePlain
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreBlind
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreRead
/-! # The inputs of hashes were read from their bytes

Each input in the log is the reading of its bytes at the place where its party stood. So strings that are apart give inputs that are apart. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (spreadOn auditOn)
variable {w w' : Both W} {l l' : Seen G}

/-- The stream of the audit, which only batches read. -/
def auditAt (W : Gear G) (g : Fix G) (t : Task G) (d : ℕ) (rid : Dig) (c : Bytes) : Stream :=
  if isBatch t then auditOn (formOf W) (narrow g) t d rid c else 0
/-- The row, by place among the parties s of the task t. -/
def spreadBy (t : Task G) (s : Finset (Party G)) (row : List Dig) : Party G → Dig := only s fun j => row.getD ((placed t (if isBatch t then s else everyone t)).idxOf j) 0
theorem spreadBy_batch {t : Task G} (b : isBatch t) (s row) : spreadBy t s row = spreadOn s row := by
  rw [spreadBy, if_pos b, placed_batch (by cases t <;> first | rfl | cases b)]; rfl
/-- No party counts as corrupt. -/
@[reducible] def nobody : Bad := ⟨fun _ => False⟩
namespace Both
/-- Party j stood on the hash v after H. It may have fallen since. -/
abbrev Stood (w : Both W) := @At nobody G W w
theorem At.stood [Bad] {j o v H} (a : w.At j o v H) : w.Stood j o v H := ⟨a.1, fun c => (mem_filter.1 c).2, a.2.2⟩
/-- The parts hold the hashes of the committees and name the task, whose key was stored on the hash that they name. -/
def Titled (w : Both W) (l : Seen G) (t : Task G) (parts : List Bytes) : Prop := Admitted w.g t parts ∧ cohorts w.g t ⊆ l ∧ ∃ name,
  W.shape parts t.committee (target t) = some (bare t, name) ∧ ∀ key ∈ keyIn t, ∃ j o v H x, name = List.ofFn v ∧ w.Stood j o v H ∧ w.wrote o H = some (key, x)
theorem Titled.eq (A : l.Apart) (sub : w.s.seen ⊆ l) {t t' parts} (h : w.Titled l t parts) (h' : w.Titled l t' parts) : t = t' := by
  letI := nobody
  obtain ⟨⟨a₁, a₂⟩, m, name, s, k⟩ := h; obtain ⟨⟨a₁', a₂'⟩, m', name', s', k'⟩ := h'
  have one {ρ ρ' v v'} (u : (Sum.inl (cohort ρ), v) ∈ l) (u' : (Sum.inl (cohort ρ'), v') ∈ l) (e : List.ofFn v = List.ofFn v') : ρ = ρ' := by
    cases List.ofFn_injective e; exact Task.keygen.inj (Hashed.rid.inj (A.eq u u')).1
  have e₁ := one (m (.tail _ (.head _))) (m' (.tail _ (.head _))) (a₁.symm.trans a₁')
  have e₂ : target t = target t' := by
    cases t <;> cases t' <;> simp only [Bool.false_eq_true, if_true, if_false] at a₂ a₂' <;>
      first | exact e₁ | exact (a₂ a₂'.1).elim | exact (a₂' a₂.1).elim | exact one (m (.head _)) (m' (.head _)) (a₂.2.symm.trans a₂'.2)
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
theorem Inv.record [Bad] {m} (h : w.Inv m) {i} (hi : i ∉ G.corrupt) {name key y} (u : (name, key, y) ∈ (w.S.desk i).named) :
    ∃ o v H x, name = List.ofFn v ∧ w.Stood i o v H ∧ w.wrote o H = some (key, x) := by
  obtain ⟨-, o, v, H, d, -, f, -, -, n⟩ := h.stores.made i hi _ u
  exact ⟨o, v, H, _, n, d.stood, f⟩
variable (w) in
/-- The input is the reading of its bytes. -/
def Read (l : Seen G) : Hashed G ⊕ (Party G × Source) ⊕ Handed G → Prop
  | .inr (.inl _) | .inl (.opening ..) => True
  | .inr (.inr c) => ∃ cts, W.cts (bare c.t) c.i c.bytes = some cts ∧ c.of = only (mates c.i c.t) cts
  | .inl (.rid t u) => (∃ ρ, .rid t u = cohort ρ) ∨
      w.Titled l t u.parts ∧ u.of = only (everyone t) u.of ∧ u.row = (Moves.placed t (everyone t)).map u.of ∧ (everyone t).Nonempty
  | .inl (.view v r u) => (∃ t, r = {} ∧ u.of = spreadBy t (everyone t) u.row ∧ ∃ n, (.inl (.rid t n), v) ∈ l) ∨ ∃ j o H, w.Stood j o v H ∧
      u.of = spreadBy o.t (tagging o.t (H.length + 1)) u.row ∧ W.common o.t (H.length + 1) o.x.rid (auditAt W w.g o.t (H.length + 1) o.x.rid u.common) u.common = some r
  | .inl (.part h tags u) => (h = 0 ∧ tags = 0 ∧ u = ⟨none, none, u.i, []⟩) ∨ ∃ v o H p, u.th = some v ∧ w.Stood u.i o v H ∧
      W.own o.t (H.length + 1) u.i (lastEntry u.i (w.A o H).2) p = some (h, tags) ∧
      (H = [] ∧ u.sum = none ∧ u.bytes = p ∨ H ≠ [] ∧ ∃ y : Bytes, y.length = 48 ∧ u.sum = some (block 48 y 0) ∧ u.bytes = p ++ y)
  | .inl (.next v r) => ∃ j o th H ts m v₀ rs, w.Stood j o th H ∧ (.inl (.opening th ts m), v₀) ∈ l ∧ Led l v₀ v rs ∧
      (rs.length < 2 ∧ r = {} ∨ 2 ≤ rs.length ∧ ∃ c : Bytes, r = { list := W.unlisted o.t.afterCommit rs.length c, aux := c.map (·.val) })
/-- Each party stands in w' where it stood in w. -/
structure Onto (w w' : Both W) : Prop where
  (g : w'.g = w.g) (K : w'.K = w.K) (at' : ∀ j o v H, w.Stood j o v H → w'.Stood j o v H)
theorem Onto.refl : Onto w w := ⟨rfl, rfl, fun _ _ _ _ => id⟩
/-- So it is if the logs and the chest have grown. -/
theorem Onto.of (g : w'.g = w.g) (K : w'.K = w.K) (n : ∀ j, (w.S.desk j).named <+: (w'.S.desk j).named) (h : Holds w.s w'.s) (sd : w.s.sends ⊆ w'.s.sends)
    (gr : Grows w.s.toChest w'.s.toChest) : Onto w w' := ⟨g, K, fun j o v H ⟨b₁, b₂, b₃, b₄, ⟨κ, b₅, b₆⟩, b₇⟩ => by
  letI := nobody
  refine ⟨b₁, b₂, b₃, b₄, ⟨κ, by obtain ⟨r, e⟩ := n j; rw [← e]; exact heldIn_append b₅ r, g ▸ b₆.mono h.seen sd⟩, fun k => ?_⟩
  obtain ⟨a, b⟩ := b₇ k
  refine ⟨gr.entered a, ?_⟩
  rw [K]
  by_cases c : isBatch o.t
  · rw [if_pos c] at b ⊢
    exact ⟨b.1, b.2.1.imp (fun u => by rw [gr.name (.inl u)]; exact u) gr.open, h.rks b.2.2⟩
  rw [if_neg c] at b ⊢
  refine ⟨⟨gr.roles _ _ b.1.1, b.1.2.mono h.seen⟩, ?_⟩
  replace b := b.2
  by_cases d : w.s.toChest.Noted o.x.i k (o.ring k) o.x.rid
  · rw [if_pos d] at b; rw [if_pos (gr.noted d)]
    exact b.trans ⟨gr.truth _ _, fun e => by_contra fun q => gr.apart _ _ _ (d.1.resolve_left q) q e⟩
  · rw [if_neg d] at b; rw [if_neg (mt (gr.unnoted a b.2.1) d)]
    exact ⟨b.1, gr.open b.2.1, h.rks b.2.2⟩⟩
theorem Titled.mono {t parts} (h : w.Titled l t parts) (u : l ⊆ l') (V : Onto w w') : w'.Titled l' t parts :=
  let ⟨a, b, name, c, d⟩ := h; ⟨V.g ▸ a, V.g ▸ fun _ m => u (b m), name, c, fun key k => let ⟨j, o, v, H, x, e, f, g⟩ := d key k
    ⟨j, o, v, H, x, e, V.at' _ _ _ _ f, (by rw [Both.wrote, V.g, V.K] : w'.wrote o H = w.wrote o H).trans g⟩⟩
theorem Read.mono {x} (h : w.Read l x) (u : l ⊆ l') (V : Onto w w') : w'.Read l' x := by
  letI := nobody
  have eA (o H) : w'.A o H = w.A o H := by rw [Both.A, V.g, V.K]
  rcases x with (⟨t, n⟩ | ⟨v, r, n⟩ | _ | ⟨v, r⟩ | ⟨a, b, n⟩) | _ | _
  · exact h.imp_right fun h => ⟨h.1.mono u V, h.2⟩
  · exact h.imp (fun ⟨t, a, b, n, c⟩ => ⟨t, a, b, n, u c⟩) fun ⟨j, o, H, a, b, c⟩ => ⟨j, o, H, V.at' _ _ _ _ a, b, V.g ▸ c⟩
  · trivial
  · obtain ⟨j, o, th, H, ts, m, v₀, rs, a, b, c, d⟩ := h
    exact ⟨j, o, th, H, ts, m, v₀, rs, V.at' _ _ _ _ a, u b, c.mono u, d⟩
  · exact h.imp_right fun ⟨v, o, H, p, a, b, c, d⟩ => ⟨v, o, H, p, a, V.at' _ _ _ _ b, eA o H ▸ c, d⟩
  · trivial
  · exact h
/-- Two inputs that were read from one string are equal, but for private parts at two places. -/
theorem Read.same (A : l.Apart) (sub : w.s.seen ⊆ l) (T : True' w.g w.s.seen w.s.sends) {x y} (h : w.Read l x) (h' : w.Read l y) (e : rawOf x = rawOf y) :
    x = y ∨ ∃ p ∈ placeOf x, ∃ p' ∈ placeOf y, p ≠ p' := by
  letI := nobody
  have A₀ := A.mono sub
  have rid {j o v H t n} (a : w.Stood j o v H) (c : (.inl (.rid t n), v) ∈ l) : False := let ⟨_, _, u⟩ := a.2.2.2.2.1; (u.mono sub fun _ => id).ne_rid A c
  rcases x with x | x | x <;> rcases y with y | y | y
  rotate_left
  · cases e
  · cases x <;> try cases e
    exact .inr ⟨_, rfl, _, rfl, nofun⟩
  · cases e
  · exact .inl (by cases e; rfl)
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
  replace e : x.raw = y.raw := Sum.inl.inj e
  cases x <;> cases y <;> try cases e
  · rename_i t u t' u'
    obtain ⟨of, parts, row⟩ := u; obtain ⟨of', parts', row'⟩ := u'
    obtain ⟨rfl, rfl⟩ := Raw.rid.inj e
    have some {t : Task G} {of : Party G → Dig} (n : (everyone t).Nonempty) : [] ≠ (Moves.placed t (everyone t)).map of := fun e => by
      have := congrArg List.length e; rw [List.length_map, length_placed] at this; exact n.card_pos.ne this
    obtain ⟨ρ, a⟩ | ⟨a, b, c, d⟩ := h <;> obtain ⟨ρ', a'⟩ | ⟨a', b', c', d'⟩ := h'
    · cases a; obtain ⟨rfl, a₂⟩ := Hashed.rid.inj a'
      obtain ⟨rfl, p, -⟩ := Nonces.mk.inj a₂
      have := congrArg List.length (List.cons.inj p).1
      rw [List.length_replicate, List.length_replicate] at this; subst this; exact .inl rfl
    · cases a; exact (some d' c').elim
    · cases a'; exact (some d c).elim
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
/-- The parts of each process name its task, and each share was stored under the hash on which its party stood. -/
def Kept : Prop := (∀ i p a, (w.S.desk i).procs p = some a → w.Titled w.s.seen a.proc.t a.proc.parts) ∧
  ∀ j run x y notes, .step j run x y notes ∈ w.S.log.events → ∀ key ∈ y.stored, ∃ o v H z, y.name = List.ofFn v ∧ w.Stood j o v H ∧ w.wrote o H = some (key, z)
variable (w) in
/-- The inputs of hashes are apart and were read from their bytes, and the ciphertexts and keys are sound. -/
def Fine : Prop := w.s.Good ∧ (∀ a ∈ w.s.seen, w.Read w.s.seen a.1) ∧ w.Kept
/-- The books b with the log of hashes l. -/
abbrev _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.logged' (l : Seen G) (b : Books W) : Books W := relog (fun _ => l) b
theorem logged_eq {B : Books W} {s : Mid G} (e : B.chest = s.toChest) (l) (L : Log (layered W)) : logged' s.seen { logged' l B with log := L } = { B with log := L } := by
  obtain ⟨_, c, _⟩ := B; cases e; rfl
variable (w) in
/-- If no string or run key has collided, the budget and the caps hold and each input came as bytes, the books say the same word, and the relation holds again but for the log of hashes. -/
def StepsFed [Bad] (i : Party G) (run : ℕ) (x : Command (types G Unit) ⊕ Order G) (m : ℕ) : Prop := let y := w.left i x
  y.2.Apart → y.2.Clean → Fits W w.g y.2 w.K → Budget (w.seats i run x).log → Capped (w.seats i run x).log → ∃ B d z u used fedX opened,
    acts w.g (stepping i x) w.B w.σ = .pure ((y.1.1, B), d, z, u, used) ∧ Akin B.chest.seen y.2.seen ∧
    let w' : Both W := ⟨w.g, w.seats i run x, y.2, logged' y.2.seen { B with log := w.B.log.add (.step i run x y.1.1 []) }, d, z, u, used, fedX, opened, w.K⟩
    w'.Inv m ∧ w'.Fine
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
