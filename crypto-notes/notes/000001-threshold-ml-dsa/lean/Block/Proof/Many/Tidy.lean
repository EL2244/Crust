import Block.Proof.Many.Quiet
/-! # What the game with many keys keeps true -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

section
variable {τ O : _} {RO : O → Type} {S : Scheme τ O RO} {w : Log S} {i n x o notes}
theorem started_add {j k c} : (w.add (.step i n x o notes)).Started j k c ↔ w.Started j k c ∨ (j = i ∧ k = n ∧ x = .inl c) := by
  simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨a, b, q⟩ => q.symm.imp (fun q => ⟨a, b, q⟩) fun q => ⟨q.1, q.2.1, q.2.2.1.symm⟩,
    fun q => q.elim (fun ⟨a, b, q⟩ => ⟨a, b, .inr q⟩) fun q => ⟨o, notes, .inl ⟨q.1, q.2.1, q.2.2.symm, rfl, rfl⟩⟩⟩
theorem noted_add {j k y} : (w.add (.step i n x o notes)).Noted j k y ↔ w.Noted j k y ∨ (j = i ∧ k = n ∧ y ∈ notes) := by
  simp only [Log.Noted, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨a, b, c, q, m⟩ => q.symm.imp (fun q => ⟨a, b, c, q, m⟩) fun q => ⟨q.1, q.2.1, by rw [← q.2.2.2.2]; exact m⟩,
    fun q => q.elim (fun ⟨a, b, c, q, m⟩ => ⟨a, b, c, .inr q, m⟩) fun q => ⟨x, o, notes, .inl ⟨q.1, q.2.1, rfl, rfl, rfl⟩, q.2.2⟩⟩
theorem corrupt_add : (w.add (.step i n x o notes)).Corrupt = w.Corrupt := by funext j; simp [Log.Corrupt, Log.add]
end
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {x : Command τ ⊕ In} {s : Option ℕ}

theorem Ours.named {z : Prep × Keys} {o} (h : Ours g z o) : z.1.named o ≠ none := by cases h <;> simp [*]
theorem Ours.mono {z z' : Prep × Keys} (nm : ∀ o x, z.1.named o = some x → z'.1.named o = some x)
    (nu : ∀ o c N, z.1.named o = some (.keygen c, N) → z'.2.number o = z.2.number o) {o} (h : Ours g z o) : Ours g z' o := by
  induction h with
  | born a b => exact .born (nm _ _ a) ((nu _ _ _ a).trans b)
  | next a b _ ih => exact .next (nm _ _ a) b ih
theorem Ours.unique {z : Prep × Keys} {o j} (h : Ours g z o) (h' : Ours j z o) : g = j := by
  induction h with
  | born a b => cases h' with
    | born _ b' => exact b.symm.trans b'
    | next a' b' => cases a.symm.trans a'; cases b'
  | next a b _ ih => cases h' with
    | born a' => cases a.symm.trans a'; cases b
    | next a' b' c => cases a.symm.trans a'; cases b.symm.trans b'; exact ih c

def one (Q : Caps) (bad : ℕ → Prop) : Kind Pair := ⟨fun _ _ s => s, fun _ _ s => s, fun sid t N z => (z.1.name Q bad sid t N, z.2)⟩
def all (G : ℕ) (Q : Caps) (bad : ℕ → Prop) : Kind Keys :=
  ⟨fun sid t k => k.key.getD (k.number (t.old.getD sid)) 0, fun sid t k => ⟨k.key, update k.number sid (k.number (t.old.getD sid))⟩,
    fun sid t N z => (z.1.nameUpTo G Q bad sid t N, if z.1.named sid = none then ⟨z.2.key, update z.2.number sid z.1.count.1⟩ else z.2)⟩
theorem all_drawn (sid t N z) : ((all G Q bad).name sid t N z).1.drawn = z.1.drawn := by
  simp only [all, Prep.nameUpTo]; split_ifs <;> rfl
abbrev Cfg (G : ℕ) (Q : Caps) := Config (many G Q)
structure Tidy (bad : ℕ → Prop) (w : Cfg G Q) : Prop where
  corrupt : w.log.Corrupt = bad
  fit : ∀ sid t N, w.shared.1.1.named sid = some (t, N) → t.Fit bad
  cap : w.shared.1.1.count.1 ≤ G
  numbered : ∀ sid c N, w.shared.1.1.named sid = some (.keygen c, N) → w.shared.1.2.number sid < w.shared.1.1.count.1
  rooted : ∀ sid, w.shared.1.1.drawn sid ≠ none → Ours (w.shared.1.2.number sid) w.shared.1 sid
  counted : ∀ (a : rounds.At) j, w.shared.1.1.drawn a.1.sid = none → w.shared.2.counted a j = none
  clean : ∀ i sid, w.shared.1.1.drawn sid = none → Clean sid (w.state i)
  facts : ∀ i, Facts w.shared.1.1.named i (w.state i)
  once : ∀ i n c c', w.log.Started i n c → w.log.Started i n c' → c = c'
  runs : ∀ i n ρ, (w.state i).runs n = some ρ → ∃ c, w.log.Started i n c ∧ session c = runSession ρ
  noted : ∀ i n y, w.log.Noted i n y → ∃ c, w.log.Started i n c ∧ (∀ sid, session c = some sid → w.shared.1.1.drawn sid ≠ none) ∧
    (∀ z, y = .release z → ∃ r, c = .sign r ∧ i ∈ r.signers) ∧ ∀ k, y = .key k → session c ≠ none
  joined : ∀ v ∈ w.shared.1.1.joined, w.shared.1.1.drawn (home v) ≠ none
  coined : ∀ v, w.shared.1.1.coins.lookup v ≠ none → w.shared.1.1.drawn (home v) ≠ none
theorem Tidy.lt {w : Cfg G Q} (T : Tidy bad w) {o} (h : Ours g w.shared.1 o) : g < G := by
  induction h with
  | born a b => exact b ▸ (T.numbered _ _ _ a).trans_le T.cap
  | next _ _ _ ih => exact ih
theorem Tidy.sound {w : Cfg G Q} (T : Tidy bad w) (i) : Sound bad i (w.state i) w.shared :=
  ⟨T.fit, T.counted, fun o h => (T.clean i o h).stored, T.facts i⟩
/-- The step may run, and `s` is the session of its run. -/
structure Runs (w : Log (many G Q)) (i n : ℕ) (x : Command τ ⊕ In) (s : Option ℕ) : Prop where
  fresh : x.isLeft → ∀ c, ¬ w.Started i n c
  within : ∀ c, x = .inl c ∨ w.Started i n c → session c = s
  fits : ∀ sid old, x = .inl (.other (.coin sid old)) → home sid = old
theorem Tidy.idle {w : Cfg G Q} (T : Tidy bad w) (h : ∀ c, ¬ w.log.Started i n c) : (w.state i).runs n = none := by
  cases e : (w.state i).runs n; exacts [rfl, let ⟨c, s, _⟩ := T.runs _ _ _ e; (h c s).elim]
theorem Tidy.within {w : Cfg G Q} (T : Tidy bad w) (R : Runs w.log i n x s) (ρ) (e : (w.state i).runs n = some ρ) : runSession ρ = s :=
  let ⟨c, st, h⟩ := T.runs _ _ _ e; h.symm.trans (R.within c (.inr st))
/-- What a step did to the machine `m` and the world `w`. -/
structure Did (G : ℕ) (Q : Caps) (bad : ℕ → Prop) (i n : ℕ) (x : Command τ ⊕ In) (s : Option ℕ) (m : Machine) (w : World Keys) (r : Res × World Keys) : Prop where
  edit : Edit s n m r.1.2
  facts : Facts w.1.1.named i r.1.2
  within : ∀ ρ, r.1.2.runs n = some ρ → runSession ρ = s
  release : ∀ y ∈ r.1.1.2, (∀ z, y = .release z → Signs i x) ∧ ∀ k, y = .key k → s ≠ none
  moved : Moved s w r.2
  drew : (r.2.1.2 = w.1.2 ∧ ∀ o, s = some o → (r.2.1.1.drawn o = none ↔ w.1.1.drawn o = none)) ∨ ∃ o t N, s = some o ∧
    w.1.1.named o = some (t, N) ∧ w.1.1.drawn o = none ∧ Reads s w.1.1 t ∧ r.2.1.1.drawn o ≠ none ∧ r.2.1.2 = (all G Q bad).next o t w.1.2
  still : ∀ sid, s = some sid → w.1.1.drawn sid = none → Still sid n x m w r
  idle : x.isRight → m.runs n = none → r.1.1.2 = [] ∧ r.1.2 = m
namespace Did
variable {m : Machine} {w : World Keys} {r : Res × World Keys} (d : Did G Q bad i n x s m w r)
include d
theorem undrawn {o} (h : r.2.1.1.drawn o = none) : w.1.1.drawn o = none := by
  by_cases e : s = some o
  · exact d.drew.elim (fun x => (x.2 o e).1 h) fun ⟨_, _, _, e', _, a, _⟩ => by cases e.symm.trans e'; exact a
  · exact (d.moved.prep o e).drawn.symm.trans h
theorem key : r.2.1.2.key = w.1.2.key := d.drew.elim (fun x => by rw [x.1]) fun ⟨_, _, _, _, _, _, _, _, x⟩ => by rw [x]; rfl
theorem number {o} (h : s ≠ some o ∨ w.1.1.drawn o ≠ none ∨ ∃ c N, w.1.1.named o = some (.keygen c, N)) :
    r.2.1.2.number o = w.1.2.number o := by
  rcases d.drew with x | ⟨o', t, N, e, nm, dr, _, _, x⟩
  · rw [x.1]
  · rw [x]
    by_cases c : o = o'
    · subst c
      rcases h with h | h | ⟨_, _, h⟩
      exacts [(h e).elim, (h dr).elim, by cases nm.symm.trans h; exact update_self ..]
    · exact update_of_ne c ..
theorem ours {j o} : Ours j r.2.1 o ↔ Ours j w.1 o :=
  ⟨Ours.mono (fun _ _ => d.moved.named ▸ id) fun _ c N h => (d.number (.inr (.inr ⟨c, N, d.moved.named ▸ h⟩))).symm,
    Ours.mono (fun _ _ => d.moved.named ▸ id) fun _ c N h => d.number (.inr (.inr ⟨c, N, h⟩))⟩
end Did
def next (w : Cfg G Q) (i n : ℕ) (x : Command τ ⊕ In) (r : Res × World Keys) : Cfg G Q :=
  ⟨w.log.add (.step i n x r.1.1.1 r.1.1.2), update w.state i r.1.2, r.2⟩
end Block.Many
