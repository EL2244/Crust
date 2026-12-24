import Graupel.Moves.Proof.SoundCore
import Graupel.Moves.Proof.SoundCalls
/-! # The steps of signing -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} {C : Scene E L kem} {w w' : World E L kem} {s : Seat L} {r : ℕ}
  {q : Request L} {ek : Seat L → kem.EK} {b : Bool} {α β : Type} {n : ℕ}

variable (C s r q ek b) in
/-- The answers to the calls of the code of signing. -/
def calls : Host (Graupel.Call.Ans (E := E)) (World E L kem)
  | .oracle z => serves C s r q ek b (.oracle (.inl z))
  | .hash x => serves C s r q ek b (.hash (.inl x))
  | .prf j x => serves C s r q ek b (.key (.sign j x))
variable (C s) in
/-- J stays under quiet calls, and it gives the invariant and the share that p describes. -/
structure Firm (p : Secrets) (o : Option Digest) (J : World E L kem → Prop) : Prop where
  stays : ∀ w w', J w → Inv C w' → Quiet w w' → J w'
  inv : ∀ w, J w → Inv C w
  honest : ∀ w, J w → s ∉ w.v.fallen
  own : ∀ w, J w → Fine C w → p.id = s.2 ∧ p.N = L.n s.1 ∧ Keeps w.v s o
variable (C) in
/-- In the states of J that are fine, P holds. -/
def Sure (J P : World E L kem → Prop) : Prop := ∀ w, J w → Fine C w → P w
/-- The code keeps J, and its result meets G. -/
structure Safe (H : Host (Graupel.Call.Ans (E := E)) (World E L kem)) (J : World E L kem → Prop) (x : Code E α)
    (G : α → Prop := fun _ => True) : Prop where
  run : ∀ {w}, J w → Must H x (fun a w' => J w' ∧ G a) w
variable {p : Secrets} {o : Option Digest} {J P : World E L kem → Prop} {G : α → Prop}
/-- J together with a fact that later states keep. -/
theorem Firm.with (f : Firm C s p o J) (m : ∀ w w', Le w w' → P w → P w') : Firm C s p o fun w => J w ∧ (Fine C w → P w) :=
  ⟨fun w w' j i h => ⟨f.stays w w' j.1 i h, fun a => m _ _ h.le (j.2 (a.anti h.toGrows))⟩, fun w j => f.inv w j.1,
    fun w j => f.honest w j.1, fun w j => f.own w j.1⟩
theorem Firm.root (f : Firm C s p o J) (d : Digest) : Firm C s p o fun w => J w ∧ (Fine C w → Root C w.tr.hashed d s.1 o) :=
  f.with fun _ _ m h => h.mono m.hashed
theorem Sure.left {K : World E L kem → Prop} (h : Sure C J P) : Sure C (fun w => J w ∧ K w) P := fun w j => h w j.1
theorem Sure.right : Sure C (fun w => J w ∧ (Fine C w → P w)) P := fun _ j => j.2
namespace Safe
variable {H : Host (Graupel.Call.Ans (E := E)) (World E L kem)}
theorem pure {a : α} (h : G a := by trivial) : Safe H J (Pure.pure a) G := ⟨fun j => ⟨j, h⟩⟩
theorem bind {x : Code E β} {f : β → Code E α} (h : Safe H J x) (k : ∀ a, Safe H J (f a) G) : Safe H J (x >>= f) G :=
  ⟨fun j => (h.run j).bind fun a _ y => (k a).run y.1⟩
theorem seq {x : Code E β} {f : β → Code E α} {G : β → Prop} {P} (j : J w) (h : Safe H J x G)
    (k : ∀ a w', J w' → G a → Must H (f a) P w') : Must H (x >>= f) P w := (h.run j).bind fun a w' y => k a w' y.1 y.2
theorem map {x : Code E β} {f : β → α} (h : Safe H J x) : Safe H J (f <$> x) := h.bind fun _ => pure
theorem ite {c : Prop} [Decidable c] {x y : Code E α} (h : c → Safe H J x G) (h' : ¬ c → Safe H J y G) :
    Safe H J (if c then x else y) G := ⟨fun j => .ite (fun c => (h c).run j) fun c => (h' c).run j⟩
theorem all {f : Fin n → Code E α} (h : ∀ k, Safe H J (f k) G) : Safe H J (Common.each n f) fun v => ∀ k, G (v k) := ⟨fun j =>
  Must.each (fun _ => J) (fun _ a _ => G a) j fun k _ j => ((h k).run j).mono fun _ _ y => ⟨y.1, y.2, fun _ _ _ => id⟩⟩
theorem weak {x : Code E α} (h : Safe H J x G) : Safe H J x := ⟨fun j => (h.run j).mono fun _ _ y => ⟨y.1, trivial⟩⟩
theorem each {f : Fin n → Code E α} (h : ∀ k, Safe H J (f k)) : Safe H J (Common.each n f) := (all h).weak
theorem forEach {l : Fin n → Option β} {f : Fin n → β → Code E α} (h : ∀ k v, l k = some v → Safe H J (f k v) G) :
    Safe H J (Graupel.forEach l f) fun y => ∀ k, ∀ a ∈ y k, G a := by
  refine all (G := fun y => ∀ a ∈ y, G a) fun k => ?_
  rcases e : l k with _ | v
  · exact pure fun _ h => nomatch h
  · exact ⟨fun j => ((h k v e).run j).map fun a _ g => ⟨g.1, fun _ h => Option.some.inj h ▸ g.2⟩⟩
theorem mapM {f : β → Code E α} (h : ∀ a, Safe H J (f a)) (l : List β) : Safe H J (l.mapM f) := by
  induction l with
  | nil => exact pure
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure
theorem openAll (S : Finset Party) {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j x, Safe H J (commit j x)) (l x) :
    Safe H J (Graupel.openAll S commit l x) := by
  unfold Graupel.openAll; exact map (each fun _ => ite (fun _ => (h _ _).map) fun _ => pure)
theorem oracle (z : Oracle) : Safe (calls C s r q ek b) J (Graupel.oracle z) := ⟨by rintro w j _ _ rfl; exact ⟨j, trivial⟩⟩
theorem pick (A μ x) : Safe (calls C s r q ek b) J (pickChallenge A μ x) := by
  unfold pickChallenge shake; exact bind (each fun _ => oracle _) fun _ => bind (each fun _ => (oracle _).map) fun _ => pure
theorem message (k m) : Safe (calls C s r q ek b) J (digest shake k m) := by
  unfold digest shake; exact bind (oracle _) fun _ => bind (oracle _) fun _ => pure
end Safe

/-! ## The hash and the keys -/
variable (f : Firm C s p o J)
include f
theorem Firm.hashed (x : HashInput E) (j : J w) : Must (calls C s r q ek b) (Graupel.hash x)
    (fun y w' => J w' ∧ y = C.F.hash (.inl x) ∧ .inl x ∈ w'.tr.hashed) w := fun _ w' h =>
  have ⟨u, i, m, v⟩ := call_hash (q := q) (ek := ek) (b := b) (f.inv w j) h ⟨nofun, nofun⟩
  ⟨f.stays w w' j i m, u, v⟩
theorem Firm.hash (x : HashInput E) : Safe (calls C s r q ek b) J (Graupel.hash x) :=
  ⟨fun j => (f.hashed x j).mono fun _ _ y => ⟨y.1, trivial⟩⟩
/-- The hash of an input that continues a digest goes back to the same name. -/
theorem Firm.next {x : HashInput E} {d} (e : parent x = some d) (h : Sure C J (Root C ·.tr.hashed d s.1 o)) (j : J w) :
    Must (calls C s r q ek b) (Graupel.hash x) (fun y w' => J w' ∧ (Fine C w' → Root C w'.tr.hashed y s.1 o)) w :=
  (f.hashed x j).mono fun _ w' y => ⟨y.1, fun g => y.2.1 ▸ .next y.2.2 e (h w' y.1 g)⟩
theorem Firm.coined {string u x} (j : J w) (h : u ≠ .coinOpener → Fine C w → Owns w s string) :
    Must (calls C s r q ek b) (coins p string u x) (fun _ w' => J w' ∧ (Fine C w' → Owns w' s string)) w := fun _ w' a =>
  have ⟨i, m, v⟩ := call_sign (f.inv w j) (f.honest w j) a fun g =>
    have ⟨e, _, k⟩ := f.own w j g; ⟨o, k, .inr ⟨e, string, u, x, by rw [e], (h · g)⟩⟩
  ⟨f.stays w w' j i m, fun g => v g _ _ _ _ rfl⟩
theorem Firm.coins {string} (h : Sure C J (Owns · s string)) (u x) : Safe (calls C s r q ek b) J (Graupel.coins p string u x) :=
  ⟨fun j => (f.coined j fun _ => h _ j).mono fun _ _ y => ⟨y.1, trivial⟩⟩
variable {t : Task} (g : Sure C J fun _ => Task.Good p t)
include g
theorem Firm.pair {view k x} (h : Sure C J (Root C ·.tr.hashed view s.1 o)) (m : k ∈ t.signers.erase p.id)
    (e : (∃ m a d, x = .pad (min p.id k) (max p.id k) m ⟨view, a, d⟩) ∨ ∃ i, x = .gate (min p.id k) (max p.id k) view i) :
    Safe (calls C s r q ek b) J (call (Graupel.Call.prf k x)) := ⟨fun {w} j _ w' a =>
  have ⟨i, u, _⟩ := call_sign (f.inv w j) (f.honest w j) a fun z =>
    have ⟨d, N, k⟩ := f.own w j z
    ⟨o, k, .inl ⟨d ▸ ne_of_mem_erase m, N ▸ (g w j z).2 _ (mem_of_mem_erase m), view, h w j z, d ▸ e⟩⟩
  ⟨f.stays w w' j i u, trivial⟩⟩
theorem Firm.pad {view} (h : Sure C J (Root C ·.tr.hashed view s.1 o)) (m a d) :
    Safe (calls C s r q ek b) J (Graupel.pad p t.signers m ⟨view, a, d⟩) := by
  unfold Graupel.pad; exact .map (.each fun _ => .ite (fun e => f.pair g h e (.inl ⟨_, _, _, rfl⟩)) fun _ => .pure)
theorem Firm.commitW {rid string} (h : Sure C J (Root C ·.tr.hashed rid s.1 o)) (c : Sure C J (Owns · s string)) (a x) :
    Safe (calls C s r q ek b) J (Graupel.commitW p t.signers string rid a x) fun y => y.1.string = string := by
  unfold Graupel.commitW
  exact .bind (f.coins c _ _) fun _ => .bind (f.coins c _ _) fun _ => .bind (f.pad g h _ _ _) fun _ => .bind (f.coins c _ _) fun _ =>
    .bind (.oracle _) fun _ => .pure rfl
theorem Firm.gated {view} (h : Sure C J (Root C ·.tr.hashed view s.1 o)) (x) :
    Safe (calls C s r q ek b) J (Graupel.gated p t.signers view x) := by
  have value (i : Party → Party) : Safe (calls C s r q ek b) J (Graupel.forEach (fun j => if j ∈ t.signers.erase p.id then some () else none)
      fun j _ => call (Graupel.Call.prf j (.gate (min p.id j) (max p.id j) view (i j)))) :=
    Safe.weak (.forEach (G := fun _ => True) fun k _ e => f.pair (k := k) g h (by_contra fun n => by rw [if_neg n] at e; cases e) (.inr ⟨_, rfl⟩))
  unfold Graupel.gated
  exact .bind (value _) fun _ => .bind (value _) fun _ => .map (Safe.forEach fun _ _ _ => (Safe.oracle _).map).weak
theorem Firm.shareValue {view} (h : Sure C J (Root C ·.tr.hashed view s.1 o)) (a) {k : Graupel.Kept E × Pick}
    (c : Sure C J (Owns · s k.1.string)) : Safe (calls C s r q ek b) J (Graupel.shareValue p t.signers view a k) := by
  unfold Graupel.shareValue
  exact .bind (f.hash _) fun _ => .bind (f.coins c _ _) fun _ => .map (f.pad g h _ _ _)
theorem Firm.shareResponse {view} (h : Sure C J (Root C ·.tr.hashed view s.1 o)) (rid a) {k : (Graupel.Kept E × Pick) × Fin P4}
    (c : Sure C J (Owns · s k.1.1.string)) : Safe (calls C s r q ek b) J (Graupel.shareResponse p t.signers rid view a k) := by
  obtain ⟨⟨kept, x, y⟩, v⟩ := k
  unfold Graupel.shareResponse
  exact .bind (f.hash _) fun _ => .bind (.each fun _ => f.hash _) fun _ => .bind (f.hash _) fun _ => .bind (f.hash _) fun _ =>
    .bind (.each fun _ => .oracle _) fun _ => .bind (f.coins c _ _) fun _ => .bind (f.coins c _ _) fun _ => .bind (f.coins c _ _) fun _ =>
    .bind (.oracle _) fun _ => .bind (f.pad g h _ _ _) fun _ => .bind (f.pad g h _ _ _) fun _ => .pure
omit f g

/-! ## One step -/
section
variable {D : Digest → Prop} {O : Seed → Prop} {st : State E}
theorem Good.put (h : Good D O st) {x} (y : Run.Good st.secrets D O x) : Good D O (st.put r x) :=
  ⟨h.1, fun r' => by
    simp only [State.put]; rcases eq_or_ne r' r with rfl | n
    · rwa [update_self]
    · rw [update_of_ne n]; exact h.2.1 r', h.2.2⟩
theorem Good.store (h : Good D O st) {rid x} (y : Batch.Good st.secrets D O rid x) : Good D O (st.store rid x) :=
  ⟨h.1, h.2.1, fun d z m => by
    simp only [State.store] at m; rcases eq_or_ne d rid with rfl | n
    · rw [update_self] at m; cases m; exact y
    · rw [update_of_ne n] at m; exact h.2.2 d z m⟩
theorem Good.both (h : Good D O st) {rid x y} (a : Run.Good st.secrets D O x) (c : Batch.Good st.secrets D O rid y) :
    Good D O ((st.put r x).store rid y) := (h.put a).store c
end
theorem mem_pair {x : Option α} {y : Option β} {k : α × β} (m : (do pure (← x, ← y) : Option (α × β)) = some k) : k.1 ∈ x := by
  cases x <;> cases y <;> cases m; rfl
theorem mem_left {c : Prop} [Decidable c] {x : Option α} {k : α} (m : (if c then x else none) = some k) : k ∈ x := by
  split at m; exact m; cases m
theorem mem_right {c : Prop} [Decidable c] {x : Option α} {k : α} (m : (if c then none else x) = some k) : k ∈ x := by
  split at m; cases m; exact m
/-- A step of signing makes no clash, leaves the keys alone, and opens only on a request that names the party. -/
theorem signs (i : Inv C w) (hs : s ∉ w.v.fallen) {st : State E}
    (pre : Fine C w → st.secrets.id = s.2 ∧ st.secrets.N = L.n s.1 ∧ Signs C w s st) (x : Input)
    (string : Seed) : Must (serves C s r q ek b) (fed string ((Graupel.step st r x).via signing)) (fun y w' => Inv C w' ∧ Quiet w w' ∧
      y.2.secrets = st.secrets ∧ (Fine C w' → Signs C w' s y.2 ∧
        ∀ v m g, y.1 = .openers v m g → ∃ S rid I msg, x = .sign S rid I msg ∧ s.2 ∈ S)) w := by
  refine Must.fed string (Must.via (H := calls C s r q ek b) (fun x _ => by cases x <;> exact fun _ _ => id) ?_)
  let o := (w.v.origin s).map (·.1)
  let J (u : World E L kem) := Inv C u ∧ Quiet w u
  let D (u : World E L kem) (d : Digest) := Root C u.tr.hashed d s.1 o
  have base : Sure C J fun u => st.secrets.id = s.2 ∧ st.secrets.N = L.n s.1 ∧ Keeps u.v s o ∧ Good (D u) (Owns u s) st := fun u j a => by
    obtain ⟨e, N, h⟩ := pre (a.anti j.2.toGrows)
    obtain ⟨o', k, h⟩ := h.mono j.2.le
    obtain rfl : o' = o := k.1.trans (by rw [j.2.origin])
    exact ⟨e, N, k, h⟩
  have f : Firm C s st.secrets o J := ⟨fun _ _ j i h => ⟨i, j.2.trans h⟩, fun _ j => j.1, fun _ j => j.2.still ▸ hs,
    fun u j a => have := base u j a; ⟨this.1, this.2.1, this.2.2.1⟩⟩
  have good : Sure C J fun u => Good (D u) (Owns u s) st := fun u j a => (base u j a).2.2.2
  have j : J w := ⟨i, .refl w⟩
  generalize e : (fun (y : Output × State E) w' => Inv C w' ∧ _) = P
  have fin {u y st'} (j : J u) (k : st'.secrets = st.secrets) (h : Fine C u → Good (D u) (Owns u s) st')
      (z : ∀ v m g, y = .openers v m g → Fine C u → ∃ S rid I msg, x = .sign S rid I msg ∧ s.2 ∈ S := by exact nofun) : P (y, st') u :=
    e ▸ ⟨j.1, j.2, k, fun a => ⟨⟨o, (base u j a).2.2.1, h a⟩, fun v m g y => z v m g y a⟩⟩
  have refuse {u} (j : J u) : P (.refused, st) u := fin j rfl (good u j)
  have stop {u} (j : J u) : P (.dropped, st.put r .idle) u := fin j rfl fun a => (good u j a).put trivial
  have drop {u} (j : J u) (rid) : P (.dropped, (st.put r .idle).store rid .dropped) u :=
    fin j rfl fun a => (good u j a).both trivial trivial
  have run {y} (h : st.run r = y) : Sure C J fun u => Run.Good st.secrets (D u) (Owns u s) y := fun u j a => h ▸ (good u j a).2.1 r
  have batch {rid y} (h : st.batch rid = some y) : Sure C J fun u => Batch.Good st.secrets (D u) (Owns u s) rid y :=
    fun u j a => (good u j a).2.2 rid y h
  clear e
  unfold Graupel.step
  dsimp only
  split
  · refine .ite (fun c string => ?_) fun _ => refuse j
    refine (f.next rfl (fun u j a => (good u j a).1) j).bind fun tid u j => ?_
    refine ((f.root tid).coined j (absurd rfl)).bind fun _ u j => ?_
    rintro _ _ rfl
    exact fin j.1.1 rfl fun a => (good _ j.1.1 a).put ⟨⟨c.1, c.2.2⟩, j.2 a, j.1.2 a⟩
  · rename_i h
    exact .ite (fun _ => fin j rfl fun a => (good _ j a).put (run h _ j a)) fun _ => stop j
  · rename_i h
    refine .ite (fun _ => stop j) fun _ => ((Safe.openAll _ (fun _ _ => .oracle _) _ _).run j).bind fun y u ⟨j, _⟩ => ?_
    split
    · exact stop j
    refine ((Safe.oracle _).run j).bind fun coin u ⟨j, _⟩ => ?_
    refine Safe.seq j (by exact .each fun _ => .bind (.oracle _) fun _ => .oracle _) fun α u j _ => ?_
    refine (f.next rfl (fun u j a => (run h u j a).2.2) j).bind fun sid u j => ?_
    refine ((Safe.mapM (fun _ => (f.root sid).hash _) _).run j).bind fun _ u ⟨j, _⟩ => ?_
    refine ((f.root sid).next rfl .right j).bind fun rid u j => .ite (fun _ => ?_) fun _ => stop j.1.1
    refine ((Safe.forEach fun _ _ _ => ((f.root sid).root rid).commitW (fun u j a => (run h u j.1.1 a).1) .right
      (fun u j a => (run h u j.1.1 a).2.1) _ _).run j).bind fun y u ⟨j, z⟩ => ?_
    refine fin j.1.1 rfl fun a => (good _ j.1.1 a).both trivial ⟨(run h u j.1.1 a).1, j.2 a, fun n k m => ?_⟩
    obtain ⟨v, m', rfl⟩ := Option.mem_map.1 m
    exact z n v m' ▸ (run h u j.1.1 a).2.1
  · split
    · rename_i h
      refine .ite (fun _ => (f.next rfl (fun u j a => (batch h u j a).2.1) j).map fun view u j => ?_) fun _ => drop j _
      refine fin j.1 rfl fun a => (good _ j.1 a).both trivial ⟨(batch h u j.1 a).1, j.2 a, fun n k m => ?_⟩
      obtain ⟨v, m', rfl⟩ := Option.mem_map.1 m
      exact (batch h u j.1 a).2.2 n v m'
    · exact refuse j
  · split
    · rename_i h
      refine .ite (fun c => ?_) fun _ => refuse j
      refine ((Safe.message _ _).run j).bind fun μ u ⟨j, _⟩ => ?_
      refine (f.next rfl (fun u j a => (batch h u j a).2.1) j).bind fun view u j => ?_
      refine (((f.root view).gated (fun u j a => (batch h u j.1 a).1) .right _).run j).bind fun y u ⟨j, _⟩ => ?_
      refine fin j.1 rfl (fun a => ?_) fun _ _ _ _ a => ⟨_, _, _, _, rfl, c.1 ▸ (base u j.1 a).1 ▸ (batch h u j.1 a).1.1⟩
      have ⟨t, v, k⟩ := batch h u j.1 a
      exact (good _ j.1 a).both ⟨t, j.2 a, fun n y m => k n y (mem_left m)⟩ ⟨t, v, fun n y m => k n y (mem_right m)⟩
    · exact refuse j
  · rename_i h
    refine .ite (fun _ => refuse j) fun _ => .ite (fun _ => drop j _) fun _ => ?_
    refine ((Safe.forEach (G := fun _ => True) fun _ _ _ => (Safe.openAll _ (fun _ _ => .oracle _) _ _).bind fun y => ?_).run j).bind
      fun c u ⟨j, _⟩ => .ite (fun _ => drop j _) fun _ => ?_
    · split
      · exact .pure
      · exact (Safe.pick ..).map
    refine (f.next rfl (fun u j a => (run h u j a).2.1) j).bind fun view u j => ?_
    refine ((Safe.forEach fun n k m => (f.root view).shareValue (fun u j a => (run h u j.1 a).1) .right n fun u j a =>
      (run h u j.1 a).2.2 n k.1 (mem_pair m)).run j).map
      fun y u ⟨j, _⟩ => ?_
    exact fin j.1 rfl fun a => .put (good _ j.1 a) ⟨(run h u j.1 a).1, j.2 a, fun n k m => (run h u j.1 a).2.2 n k.1 (mem_pair m)⟩
  · rename_i h
    refine .ite (fun _ => refuse j) fun _ => .ite (fun _ => drop j _) fun _ => ?_
    refine (f.next rfl (fun u j a => (run h u j a).2.1) j).bind fun view u j => ?_
    refine ((Safe.forEach fun n k m => (f.root view).shareResponse (fun u j a => (run h u j.1 a).1) .right _ n fun u j a =>
      (run h u j.1 a).2.2 n k.1 (mem_pair m)).run j).map
      fun y u ⟨j, _⟩ => ?_
    exact fin j.1 rfl fun a => (good _ j.1 a).put trivial
  · exact refuse j
end Graupel.Reshare.Moves.Sound
