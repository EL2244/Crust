import MoulinCores.Proof.Engine.Runs.Enters
import MoulinCores.Proof.Engine.Unread

/-! # The simulator of the engine stays in step with the record of the functionality -/
noncomputable section
namespace MoulinCores.Run.InStep
open Common Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Unread
variable [Draws] {G : Setting} [G.Chosen] {α β : Type}

variable (G) in
/-- The parts of a record that count here. -/
structure Lite where (x : G.Name) (req : G.Request) (priv : G.H → Prop) (stage : ℕ) (given : G.H → ℕ → Prop)
variable (G) in
/-- The parts of the state that count here. -/
structure Abs where (stand : G.H → ℕ → G.Stand) (file : G.Dg → Option (Lite G)) (count : G.H → ℕ) (salt : G.H → Option G.Dg)
def Lite.Joined (b : Lite G) : Prop := ∀ j ∈ b.req.prog.targets, j ∉ G.corrupt → b.priv j
def lite (B : G.Record) : Lite G := ⟨B.x, B.req, fun j => (B.priv j).isSome, B.stage, fun j r => (B.given j r).isSome⟩
def abs (f : G.Func) : Abs G := ⟨f.stand, fun rid => (f.records rid).map lite, f.count, f.salt⟩
def Abs.stage (a : Abs G) (rid : G.Dg) : ℕ := (a.file rid).elim 0 (·.stage)
/-- The states of all other runs stay. -/
def Others' {γ : Type} (i : G.H) (n : ℕ) (s s' : G.H → ℕ → γ) : Prop := ∀ j m, ¬ (j = i ∧ m = n) → s' j m = s j m
theorem others_put {γ : Type} (s : G.H → ℕ → γ) (i n b) : Others' i n s (put s i n b) := fun j m h => by
  unfold put
  by_cases e : j = i
  · subst e; rw [update_self, update_of_ne fun e => h ⟨rfl, e⟩]
  · rw [update_of_ne e]
theorem put_self {γ : Type} (s : G.H → ℕ → γ) (i n b) : put s i n b i n = b := by simp [put]
/-- The effect of a call. -/
def Eff : G.Adv → Abs G → Abs G → Prop
  | .go i n, a, a' => ∀ rid b, a.stand i n = .joined rid → a.file rid = some b → b.Joined → a' = { a with stand := put a.stand i n (.going rid 1) }
  | .name rid _, a, a' => ∀ b, a.file rid = some b → b.Joined → b.stage < b.req.prog.span →
      a' = { a with file := update a.file rid (some { b with stage := b.stage + 1 }) }
  | .enter i n .., a, a' => ∀ rid r b, a.stand i n = .going rid r → a.file rid = some b → b.priv i → i ∈ b.req.prog.preparers →
      a' = if r ≤ b.req.prog.depth + 1 ∧ r ≤ b.stage + 1 then { a with
        stand := put a.stand i n (.going rid (r + 1)), file := update a.file rid (some { b with given := fun j s => b.given j s ∨ j = i ∧ s = r }) } else a
  | .judge i n _, a, a' => ∃ t, Others' i n a.stand t ∧ a' = { a with stand := t }
  | _, a, a' => a' = a
/-- Each path ends in `P`. -/
def Wp (P : α → Abs G → Prop) : G.Acts α → Abs G → Prop
  | .ret x, a => P x a
  | .draw _ k, a => ∀ b, Wp P (k b) a
  | .ask z k, a => ∀ r a', Eff z a a' → Wp P (k r) a'
theorem Wp.bind {P : α → Abs G → Prop} {P' : β → Abs G → Prop} {x : G.Acts α} {k : α → G.Acts β} {a} (h : Wp P x a)
    (h' : ∀ r a', P r a' → Wp P' (k r) a') : Wp P' (x >>= k) a := by
  induction x generalizing a with
  | ret => exact h' _ _ h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun r a' e => ih r (h r a' e)
theorem Wp.mono {P P' : α → Abs G → Prop} {x : G.Acts α} {a} (h : Wp P x a) (h' : ∀ r a', P r a' → P' r a') : Wp P' x a := by
  rw [← bind_pure x]; exact h.bind h'
theorem Wp.map {P : β → Abs G → Prop} {x : G.Acts α} {g : α → β} {a} (h : Wp (fun r => P (g r)) x a) : Wp P (g <$> x) a := by
  rw [map_eq_pure_bind]; exact h.bind fun _ _ e => e
theorem Wp.call (z : G.Adv) (a) : Wp (fun _ a' => Eff z a a') (call z) a := fun _ _ e => e
/-- The calls with an effect. -/
def loud : G.Adv → Bool | .go .. | .name .. | .enter .. | .judge .. => true | _ => false
theorem Wp.still {P : α → Prop} {x : G.Acts α} (h : x.Calls loud 0) (l : Leaves P x) (a) : Wp (fun r a' => P r ∧ a' = a) x a := by
  induction x with
  | ret => exact ⟨l, rfl⟩
  | draw _ _ ih => exact fun b => ih b (h b) (l b)
  | ask z k ih =>
    intro r a' e
    cases z <;> first | (obtain rfl : a' = a := e; exact ih r (by simpa [loud] using h.2 r) (l r)) | simp [Prog.Calls, loud] at h
theorem Wp.quiet {P : β → Abs G → Prop} {x : G.Acts α} {k : α → G.Acts β} {a} (h : x.Calls loud 0) (h' : ∀ r, Wp P (k r) a) : Wp P (x >>= k) a :=
  (Wp.still h (leaves_true x) a).bind fun r _ e => e.2 ▸ h' r
theorem hush {z : G.Adv} (e : loud z = false) : (call z : G.Acts _).Calls loud 0 := Calls.call_zero e 0
open Enters in
theorem grow_quiet (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → G.Acts (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Calls loud 0) (n : ℕ) :
    (grow (fun c => (call (Adv.hash c) : G.Acts _)) g j part n).Calls loud 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact zero_bind ih fun _ => zero_bind (hp ..) fun _ => zero_bind (hush rfl) fun _ => trivial
open Enters in
theorem trees_quiet (P : G.Program) (g : G.Dg) (m : G.Msg) (l : List G.H) :
    (trees (fun c => (call (Adv.hash c) : G.Acts _)) P g m l).Calls loud 0 := by
  induction l with
  | nil => trivial
  | cons j l ih => exact zero_bind (grow_quiet g j (fun _ _ => Calls.pure _ 0) _) fun _ => zero_bind ih fun _ => trivial
open Enters in
theorem advance_quiet (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance (fun c => (call (Adv.hash c) : G.Acts _)) X P j v sent e).Calls loud 0 := by
  unfold advance
  dsimp only
  split
  · trivial
  · refine Calls.ite trivial (zero_bind (hush rfl) fun _ => ?_)
    refine Calls.ite (zero_bind (hush rfl) fun y => ?_) (Calls.ite (zero_bind (hush rfl) fun y => ?_) (zero_bind trivial fun y => ?_)) <;>
      exact Calls.ite (zero_bind (trees_quiet ..) fun _ => trivial) trivial
theorem advance_view (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    Leaves (fun o => ∀ v', o = some v' → v'.rid = v.rid ∧ v'.len = v.len + 1) (advance (fun c => (call (Adv.hash c) : G.Acts _)) X P j v sent e) := by
  have fin (c : Prop) [Decidable c] (y) : ∀ v', (if c then none else some ⟨v.rid, v.steps ++ [y]⟩ : Option G.View) = some v' → v'.rid = v.rid ∧ v'.len = v.len + 1 := by
    intro v' h
    split_ifs at h
    cases h
    exact ⟨rfl, List.length_append⟩
  unfold advance
  dsimp only
  split
  · exact nofun
  · split
    · exact nofun
    · refine leaves_bind (leaves_true _) fun _ _ => ?_
      split
      swap; split
      all_goals refine leaves_bind (leaves_true _) fun _ _ => ?_
      all_goals split
      all_goals exact leaves_bind (leaves_true _) fun _ _ => fin _ _
theorem spoils_keeps (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) (a) :
    Wp (fun T' a' => (T'.macs = T.macs ∧ T'.stage = T.stage) ∧ a' = a) (spoils M P t rid T) a := by
  unfold spoils
  split_ifs
  · refine Wp.quiet (hush rfl) fun r => ?_
    split
    · exact ⟨⟨rfl, rfl⟩, rfl⟩
    · split
      · exact fun _ => ⟨⟨rfl, rfl⟩, rfl⟩
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
  · exact ⟨⟨rfl, rfl⟩, rfl⟩

/-! ## Records grow -/
/-- Each record stays, and grows. -/
def Mono (a a' : Abs G) : Prop := ∀ rid b, a.file rid = some b → ∃ b', a'.file rid = some b' ∧ b'.x = b.x ∧ b'.req = b.req ∧ (∀ j, b.priv j → b'.priv j) ∧
  b.stage ≤ b'.stage ∧ ∀ j r, b.given j r → b'.given j r
/-- No record, salt or count is new. -/
structure Ext (a a' : Abs G) : Prop where
  mono : Mono a a'
  old : ∀ rid, a.file rid = none → a'.file rid = none
  (count : a'.count = a.count) (salt : a'.salt = a.salt)
theorem Mono.refl (a : Abs G) : Mono a a := fun _ b e => ⟨b, e, rfl, rfl, fun _ => id, le_rfl, fun _ _ => id⟩
theorem Mono.trans {a a' a'' : Abs G} (h : Mono a a') (h' : Mono a' a'') : Mono a a'' := fun rid b e => by
  obtain ⟨b', e', x, q, p, s, g⟩ := h rid b e
  obtain ⟨b'', e'', x', q', p', s', g'⟩ := h' rid b' e'
  exact ⟨b'', e'', x'.trans x, q'.trans q, fun j z => p' j (p j z), s.trans s', fun j r z => g' j r (g j r z)⟩
theorem Ext.trans {a a' a'' : Abs G} (h : Ext a a') (h' : Ext a' a'') : Ext a a'' :=
  ⟨h.mono.trans h'.mono, fun rid e => h'.old rid (h.old rid e), h'.count.trans h.count, h'.salt.trans h.salt⟩
theorem Ext.stand (a : Abs G) (t) : Ext a { a with stand := t } := ⟨Mono.refl a, fun _ => id, rfl, rfl⟩
theorem Ext.refl (a : Abs G) : Ext a a := Ext.stand a _
theorem Ext.file {a : Abs G} {rid b} (e : a.file rid = some b) (t s g) (hs : b.stage ≤ s) (hg : ∀ j r, b.given j r → g j r) :
    Ext a { a with stand := t, file := update a.file rid (some { b with stage := s, given := g }) } := by
  refine ⟨fun rid' b' e' => ?_, fun rid' e' => ?_, rfl, rfl⟩
  · by_cases h : rid' = rid
    · subst h; cases e.symm.trans e'
      exact ⟨{ b with stage := s, given := g }, by simp, rfl, rfl, fun _ => id, hs, hg⟩
    · exact ⟨b', (update_of_ne h ..).trans e', rfl, rfl, fun _ => id, le_rfl, fun _ _ => id⟩
  · exact (update_of_ne (by rintro rfl; cases e.symm.trans e') ..).trans e'

/-! ## The invariant -/
/-- The run has entered `c` times, and the record is named up to round `d`. -/
def Going (a : Abs G) (j : G.H) (m : ℕ) (rid : G.Dg) (q : G.Request) (c d : ℕ) : Prop := ∃ b, a.file rid = some b ∧ b.req = q ∧ b.priv j ∧ j ∈ q.prog.preparers ∧
  b.Joined ∧ a.stand j m = .going rid (min c (q.prog.depth + 1) + 1) ∧ (∀ r, 1 ≤ r → r ≤ c → r ≤ q.prog.depth + 1 → b.given j r) ∧ min d q.prog.span ≤ b.stage
def Waiting (a : Abs G) (j : G.H) (m : ℕ) (L : G.Copy) : Prop :=
  L.view.len = 0 ∧ a.stand j m = .joined L.view.rid ∧ ∃ b, a.file L.view.rid = some b ∧ b.req = L.req ∧ b.priv j ∧ j ∈ L.req.prog.preparers
/-- The claim on one run. -/
def RunOk (a : Abs G) (j : G.H) (m : ℕ) : G.Mirror → Prop
  | .joining L => Waiting a j m L
  | .live L => Going a j m L.view.rid L.req (L.view.len + 1) L.view.len
  | _ => True
structure Sync (S : G.Sim) (a : Abs G) : Prop where
  stage : ∀ rid, (S.tracks rid).elim 0 (·.stage) = a.stage rid
  macs : ∀ rid T j, S.tracks rid = some T → (T.macs j).isSome → ∃ b, a.file rid = some b ∧ b.priv j
  runs : ∀ j m, RunOk a j m (S.runs j m)
theorem RunOk.mono {a a' : Abs G} {j m} {u : G.Mirror} (h : RunOk a j m u) (e : Mono a a') (s : a'.stand j m = a.stand j m) : RunOk a' j m u := by
  cases u with
  | joining L =>
    obtain ⟨l, t, b, f, q, p, r⟩ := h
    obtain ⟨b', f', -, q', p', -⟩ := e _ b f
    exact ⟨l, s.trans t, b', f', q'.trans q, p' j p, r⟩
  | live L =>
    obtain ⟨b, f, q, p, r, J, t, g, d⟩ := h
    obtain ⟨b', f', -, q', p', s', g'⟩ := e _ b f
    exact ⟨b', f', q'.trans q, p' j p, r, fun l hl c => p' l (J l (q' ▸ hl) c), s.trans t, fun r x y z => g' j r (g r x y z), d.trans s'⟩
  | _ => trivial
/-- The name of a run and the number of rounds that it has sent. -/
def pos : G.Mirror → Option (G.Dg × ℕ) | .joining L => some (L.view.rid, 0) | .live L => some (L.view.rid, L.view.len + 1) | _ => none
theorem RunOk.pos {a : Abs G} {j m rid c} {u : G.Mirror} (h : RunOk a j m u) (e : pos u = some (rid, c)) :
    ∃ b, a.file rid = some b ∧ b.priv j ∧ (∀ r, 1 ≤ r → r ≤ c → r ≤ b.req.prog.depth + 1 → b.given j r) ∧ min (c - 1) b.req.prog.span ≤ b.stage := by
  cases u <;> cases e
  · obtain ⟨-, -, b, f, -, p, -⟩ := h
    exact ⟨b, f, p, fun r x y => by omega, by simp⟩
  · obtain ⟨b, f, q, p, -, -, -, g, d⟩ := h
    exact ⟨b, f, p, q ▸ g, q ▸ d⟩
/-- A step on the run `(i, n)` and the name `rid`. -/
structure Local (i : G.H) (n : ℕ) (rid : G.Dg) (a a' : Abs G) : Prop where
  ext : Ext a a'
  stand : Others' i n a.stand a'.stand
  stage : ∀ rid', rid' ≠ rid → a'.stage rid' = a.stage rid'
theorem Local.refl (i n rid) (a : Abs G) : Local i n rid a a := ⟨.refl a, fun _ _ _ => rfl, fun _ _ => rfl⟩
theorem Local.trans {i n rid} {a a' a'' : Abs G} (h : Local i n rid a a') (h' : Local i n rid a' a'') : Local i n rid a a'' :=
  ⟨h.ext.trans h'.ext, fun j m e => (h'.stand j m e).trans (h.stand j m e), fun r e => (h'.stage r e).trans (h.stage r e)⟩
theorem Sync.step {S S' : G.Sim} {a a' : Abs G} {i n u} (h : Sync S a) (m : Mono a a') (s : Others' i n a.stand a'.stand) (r : S'.runs = put S.runs i n u)
    (ok : RunOk a' i n u) (st : ∀ rid, (S'.tracks rid).elim 0 (·.stage) = a'.stage rid)
    (mc : ∀ rid T j, S'.tracks rid = some T → (T.macs j).isSome → (∃ T₀, S.tracks rid = some T₀ ∧ (T₀.macs j).isSome) ∨ ∃ b, a'.file rid = some b ∧ b.priv j) :
    Sync S' a' := by
  refine ⟨st, fun rid T j e z => (mc rid T j e z).elim (fun ⟨T₀, e₀, z₀⟩ => ?_) id, fun j k => ?_⟩
  · obtain ⟨b, f, p⟩ := h.macs rid T₀ j e₀ z₀
    obtain ⟨b', f', -, -, p', -⟩ := m _ b f
    exact ⟨b', f', p' j p⟩
  · rw [r]
    by_cases e : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := e; rwa [put_self]
    · rw [others_put _ _ _ _ _ _ e]; exact (h.runs j k).mono m (s j k e)
theorem Sync.note {S S' : G.Sim} {a a' : Abs G} {i n u rid T T'} (h : Sync S a) (l : Local i n rid a a') (r : S'.runs = put S.runs i n u) (ok : RunOk a' i n u)
    (e : S.tracks rid = some T) (t : S'.tracks = update S.tracks rid (some T')) (mc : T'.macs = T.macs) (st : T'.stage = a'.stage rid) : Sync S' a' := by
  refine h.step l.ext.mono l.stand r ok (fun rid' => ?_) fun rid' T'' j e' z => .inl ?_
  · rw [t]
    by_cases c : rid' = rid
    · subst c; rw [update_self]; exact st
    · rw [update_of_ne c, l.stage _ c]; exact h.stage _
  · rw [t] at e'
    by_cases c : rid' = rid
    · subst c; rw [update_self] at e'; cases e'; exact ⟨T, e, mc ▸ z⟩
    · rw [update_of_ne c] at e'; exact ⟨_, e', z⟩

/-! ## The steps -/
theorem enters {a a' : Abs G} {i n rid q c e o} (h : Going a i n rid q c c) (E : Eff (.enter i n e o) a a') :
    Local i n rid a a' ∧ a'.stage rid = a.stage rid ∧ Going a' i n rid q (c + 1) c := by
  obtain ⟨b, f, rfl, p, r, J, t, g, d⟩ := h
  have sp : b.req.prog.depth ≤ b.req.prog.span := Nat.le_add_right ..
  rw [E _ _ b t f p r]
  split_ifs with z
  · refine ⟨⟨Ext.file f _ _ _ le_rfl fun _ _ => .inl, others_put _ _ _ _, fun rid' c => ?_⟩, ?_, { b with given := fun j s => b.given j s ∨ j = i ∧ s = min c (b.req.prog.depth + 1) + 1 }, by simp, rfl, p, r, J, ?_, fun s x y w => ?_, d⟩
    · simp only [Abs.stage, update_of_ne c]
    · simp only [Abs.stage, update_self, f]; rfl
    · refine (put_self ..).trans ?_
      congr 1; omega
    · by_cases k : s ≤ c
      exacts [.inl (g s x k w), .inr ⟨rfl, by omega⟩]
  · exact ⟨.refl .., rfl, b, f, rfl, p, r, J, t.trans (by congr 1; omega), fun s x y w => g s x (by omega) w, d⟩
theorem sends_ok (X : G.Profile) (M : G.Matching) (S : G.Sim) {i n} {L : G.Copy} (T : G.Track) {a} (h : Going a i n L.view.rid L.req L.view.len L.view.len) :
    Wp (fun r a' => r.1 ≠ .stop ∧ Local i n L.view.rid a a' ∧ a'.stage L.view.rid = a.stage L.view.rid ∧ ∃ L' T', L'.view = L.view ∧ r.2.runs = put S.runs i n (.live L') ∧
      RunOk a' i n (.live L') ∧ r.2.tracks = update S.tracks L.view.rid (some T') ∧ T'.macs = T.macs ∧ T'.stage = T.stage) (sends X M S i n L T) a := by
  have pre : i ∈ L.req.prog.preparers := h.choose_spec.2.2.2.1
  unfold sends
  dsimp only
  split_ifs
  · refine Wp.bind (P := fun r a' => (r.2.macs = T.macs ∧ r.2.stage = T.stage) ∧ ∃ e o, Eff (.enter i n e o) a a') ?_ fun r a' ⟨k, e, o, E⟩ =>
      ⟨nofun, (enters h E).1, (enters h E).2.1, { L with sent := r.1 }, r.2, rfl, rfl, (enters h E).2.2, rfl, k.1, k.2⟩
    unfold sendsRound
    refine Wp.quiet (hush rfl) fun _ => Wp.quiet (hush rfl) fun _ _ _ => (Wp.call _ _).bind fun _ a' E => ?_
    exact Wp.quiet (grow_quiet _ _ (fun _ _ => Calls.ite (Calls.pure _ 0) (Calls.sample _ 0)) _) fun _ => ⟨⟨rfl, rfl⟩, _, _, E⟩
  · exact (Wp.call _ _).bind fun _ a' E => Wp.quiet (hush rfl) fun _ _ =>
      ⟨nofun, (enters h E).1, (enters h E).2.1, L, T, rfl, rfl, (enters h E).2.2, rfl, rfl, rfl⟩
theorem follows_ok {i n} {q : G.Request} {v : G.View} {c} (hc : v.len = c + 1) (T : G.Track) {a} (h : Going a i n v.rid q v.len c) (st : T.stage = a.stage v.rid) :
    Wp (fun T' a' => T'.macs = T.macs ∧ T'.stage = a'.stage v.rid ∧ Local i n v.rid a a' ∧ Going a' i n v.rid q v.len v.len) (follows q.prog v T) a := by
  obtain ⟨b, f, rfl, p, r, J, t, g, d⟩ := h
  have st : T.stage = b.stage := by rw [st, Abs.stage, f]; rfl
  have last (T₁ : G.Track) (m : T₁.macs = T.macs) (s : T₁.stage = T.stage) (e nm) : Wp (fun T' a' => T'.macs = T.macs ∧ T'.stage = a'.stage v.rid ∧ Local i n v.rid a a' ∧
      Going a' i n v.rid b.req v.len v.len) (if T.stage < v.len ∧ v.len ≤ b.req.prog.span then
        call (Adv.name v.rid e) >>= fun _ => pure { T₁ with stage := T.stage + 1, named := nm } else pure T₁) a := by
    split_ifs with z
    · refine (Wp.call _ _).bind fun _ a' E => ?_
      rw [E b f J (by omega)]
      refine ⟨m, ?_, ⟨Ext.file f _ _ _ (Nat.le_succ _) fun _ _ => id, fun _ _ _ => rfl, fun rid' c => ?_⟩, { b with stage := b.stage + 1 }, by simp, rfl, p, r, J, t, g, ?_⟩
      · simp only [Abs.stage, update_self, st]; rfl
      · simp only [Abs.stage, update_of_ne c]
      · dsimp only; omega
    · exact ⟨m, by rw [s, st, Abs.stage, f]; rfl, .refl .., b, f, rfl, p, r, J, t, g, by omega⟩
  unfold follows
  dsimp only
  split
  · refine Wp.quiet (hush rfl) fun _ => Wp.quiet (Calls.sample _ 0) fun _ => ?_
    rw [pure_bind]
    refine last _ ?_ ?_ _ _ <;> rfl
  · rw [pure_bind]
    refine last _ ?_ ?_ _ _ <;> split <;> rfl
/-- What a call on the run `(i, n)` gives, where `sent` says whether it has sent a round. -/
structure After (i : G.H) (n : ℕ) (S : G.Sim) (a : Abs G) (sent : Prop) (S' : G.Sim) (a' : Abs G) : Prop where
  (sync : Sync S' a') (ext : Ext a a') (others : Others' i n S.runs S'.runs)
  sent' : sent → ∃ rid c, pos (S.runs i n) = some (rid, c) ∧ pos (S'.runs i n) = some (rid, c + 1)
  stop : ¬ sent → S'.runs i n = S.runs i n ∨ pos (S'.runs i n) = none
variable {S : G.Sim} {a : Abs G} (h : Sync S a) (X : G.Profile) (M : G.Program → G.Matching) (i : G.H) (n : ℕ)
include h
theorem After.same : After i n S a False S a := ⟨h, .refl a, fun _ _ _ => rfl, False.elim, fun _ => .inl rfl⟩
theorem After.over {S' : G.Sim} {o a'} (E : Eff (.judge i n o) a a') (r : S'.runs = put S.runs i n .over) (t : S'.tracks = S.tracks) : After i n S a False S' a' := by
  obtain ⟨u, hu, rfl⟩ := E
  exact ⟨h.step (Mono.refl a) hu r trivial (t ▸ h.stage) fun rid T j e z => .inl ⟨T, t ▸ e, z⟩, .stand .., r ▸ others_put _ _ _ _, False.elim,
    fun _ => .inr (by rw [r, put_self]; rfl)⟩
theorem fails_ok : Wp (fun S' a' => After i n S a False S' a') (fails S i n) a := Wp.map ((Wp.call _ _).mono fun _ _ E => After.over h i n E rfl rfl)
omit h in
theorem After.of_stop {S' a'} (e : After i n S a False S' a') : After i n S a (Sent.stop ≠ (.stop : G.Sent)) S' a' := by simpa using e
theorem join_ok (y) : Wp (fun r a' => After i n S a (r.1 ≠ .stop) r.2 a') (simulator X M (.join i n y) S) a := by
  simp only [simulator]
  have ok := h.runs i n
  split
  · rename_i L hL
    split
    · rename_i T hT
      rw [hL] at ok
      obtain ⟨l, t, b, f, q, p, r⟩ := ok
      split_ifs with z
      · have J : b.Joined := fun j hj c => by
          by_cases e : j = i
          · exact e ▸ p
          · obtain ⟨b', f', p'⟩ := h.macs _ T j hT (z.1 j (by simp [e, c, ← q, hj]))
            cases f.symm.trans f'; exact p'
        refine (Wp.call _ _).bind fun _ a₁ E => ?_
        rw [E _ b t f J]
        refine (sends_ok X _ S (i := i) (n := n) (L := L) (a := { a with stand := put a.stand i n (.going L.view.rid 1) }) T ⟨b, f, q, p, r, J, (put_self ..).trans (by rw [l]; simp), fun s x y => by omega, by rw [l]; simp⟩).mono
          fun r a' ⟨ns, lo, st, L', T', v, ru, ok, tr, mc, sg⟩ => ?_
        have lo := (Local.mk (rid := L.view.rid) (Ext.stand a _) (others_put _ i n _) fun _ _ => rfl).trans lo
        refine ⟨h.note lo ru ok hT tr mc (by rw [sg, st]; exact (by rw [hT]; rfl : T.stage = _).trans (h.stage _)), lo.ext, ru ▸ others_put _ _ _ _,
          fun _ => ⟨_, 0, by rw [hL]; rfl, by rw [ru, put_self, pos, v, l]⟩, fun c => (c ns).elim⟩
      · exact Wp.map ((fails_ok h i n).mono fun _ _ => After.of_stop i n)
    · exact (After.same h i n).of_stop
  · exact (After.same h i n).of_stop
theorem reply_ok (e) : Wp (fun r a' => After i n S a (r.1 ≠ .stop) r.2 a') (simulator X M (.reply i n e) S) a := by
  simp only [simulator]
  have ok := h.runs i n
  split
  · rename_i L hL
    split
    · rename_i T hT
      rw [hL] at ok
      simp only [if_pos ok.choose_spec.2.2.2.1]
      split_ifs with z
      · refine (Wp.still (advance_quiet ..) (advance_view ..) a).bind fun o a₁ ⟨ho, e⟩ => ?_
        subst e
        rcases o with _ | v
        · exact Wp.map ((fails_ok h i n).mono fun _ _ => After.of_stop i n)
        · obtain ⟨rid, len⟩ := ho v rfl
          have st : T.stage = a₁.stage v.rid := by rw [rid]; exact (by rw [hT]; rfl : T.stage = _).trans (h.stage _)
          refine Wp.bind (Wp.bind (follows_ok (i := i) (n := n) len T (by rw [rid, len]; exact ok) st) (P' := fun T' a' => T'.macs = T.macs ∧ T'.stage = a'.stage v.rid ∧
            Local i n v.rid a₁ a' ∧ Going a' i n v.rid L.req v.len v.len) fun T₁ a₂ k => (spoils_keeps ..).mono fun T₂ a₃ ⟨u, e⟩ => ?_) fun T₂ a₂ k => ?_
          · subst e; exact ⟨u.1.trans k.1, u.2.trans k.2.1, k.2.2⟩
          refine (sends_ok X _ S (L := { L with view := v }) T₂ k.2.2.2).mono fun r a' ⟨ns, lo, st, L', T', w, ru, ok, tr, mc, sg⟩ => ?_
          have lo := k.2.2.1.trans lo
          exact ⟨h.note lo ru ok (rid ▸ hT) tr (mc.trans k.1) (by rw [sg, st]; exact k.2.1), lo.ext, ru ▸ others_put _ _ _ _,
            fun _ => ⟨_, _, by rw [hL]; rfl, by rw [ru, put_self, pos, w]; dsimp only; rw [rid, len]⟩, fun c => (c ns).elim⟩
      · exact Wp.map ((fails_ok h i n).mono fun _ _ => After.of_stop i n)
    · exact (After.same h i n).of_stop
  · exact (After.same h i n).of_stop
theorem verdict_ok (y) : Wp (fun r a' => After i n S a False r.2 a') (simulator X M (.verdict i n y) S) a := by
  simp only [simulator]
  split
  · split
    · refine Wp.quiet (hush rfl) fun _ => ?_
      split_ifs
      · exact (Wp.call _ _).bind fun _ _ E => After.over h i n E rfl rfl
      · exact Wp.map (fails_ok h i n)
    · exact After.same h i n
  · exact After.same h i n
theorem started_ok {a₁ : Abs G} {x rid b} (m : Mono a a₁) (st : ∀ rid, a₁.stage rid = a.stage rid) (s : Others' i n a.stand a₁.stand)
    (t : a₁.stand i n = .joined rid) (f : a₁.file rid = some b) (q : X.parse x = some b.req) (p : b.priv i) (r : i ∈ b.req.prog.preparers) :
    Wp (fun r a' => a' = a₁ ∧ Sync r.2 a₁ ∧ Others' i n S.runs r.2.runs ∧ pos (r.2.runs i n) = some (rid, 0)) (simulator X M (.started i n x rid) S) a₁ := by
  simp only [simulator, q]
  refine fun u => ⟨rfl, h.step m s rfl ⟨rfl, t, b, f, rfl, p, r⟩ (fun rid' => ?_) fun rid' T j e z => ?_, others_put _ _ _ _, by dsimp only; rw [put_self]; rfl⟩
  · rw [st, ← h.stage]
    simp only [Sim.note]
    by_cases c : rid' = rid
    · subst c; rw [update_self]; cases S.tracks rid' <;> rfl
    · rw [update_of_ne c]
  · simp only [Sim.note] at e
    by_cases c : rid' = rid
    · subst c
      rw [update_self] at e
      cases e
      by_cases d : j = i
      · exact .inr ⟨b, f, d ▸ p⟩
      · dsimp only at z
        rw [update_of_ne d] at z
        rcases k : S.tracks rid' with _ | T <;> rw [k] at z
        exacts [(nomatch z), .inl ⟨T, rfl, z⟩]
    · rw [update_of_ne c] at e; exact .inl ⟨T, e, z⟩

end MoulinCores.Run.InStep
