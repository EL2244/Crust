import Sylvanite.Proof.Math.Passwords.HardenSyncCall
/-!
Lemmas on records: a well-formed `Record` parses back from its bytes, parsed records are well formed, and records with
a short `kref` encode.
-/
open ENNReal
namespace Sylvanite.Pw.Harden.Sync
open Final Final.Uc Final.Model Sylvanite.Comp

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par} {α β γ δ : Type}
  {ω : Fns O fun _ : Empty => Unit} {shape : Bytes → Option Shape}
theorem read_bytes {r : Record} {b} (h₁ : r.handle.length = 32) (h₂ : r.stretch.ok) (h₃ : r.envelope.length = num(64 + digestBytes))
    (e : r.bytes = .ok b) : Record.read.all b = .ok r := by
  unfold Record.bytes at e
  cases hk : put8 r.kref with
  | error _ => rw [hk] at e; cases e
  | ok k =>
    rw [hk] at e; cases e
    rw [Parser.all_eq_ok, Record.read, List.cons_append, List.cons_append, List.cons_append, Parser.bind_of_ok (num_byte ..)]
    simp only [List.append_assoc]
    erw [if_neg (by decide), Parser.bind_of_ok (field8_eq_ok.2 ⟨_, hk, rfl⟩), Parser.bind_of_ok (take_append h₁ _),
      Parser.bind_of_ok (Stretch.read_eq_ok.2 ⟨h₂, rfl⟩), Parser.bind_of_ok (take_eq_ok.2 ⟨h₃, (List.append_nil _).symm⟩)]
    rfl

theorem read_ok {b r} (e : Record.read.all b = .ok r) : r.handle.length = 32 ∧ r.stretch.ok ∧ r.envelope.length = num(64 + digestBytes) := by
  rw [Parser.all_eq_ok, Record.read, Parser.bind_eq_ok] at e
  obtain ⟨n, _, -, e⟩ := e
  split_ifs at e
  · cases e
  · simp only [Parser.bind_eq_ok, take_eq_ok, Stretch.read_eq_ok] at e
    obtain ⟨_, _, -, _, _, h, _, _, h', _, _, h'', e⟩ := e
    cases e; exact ⟨h.1, h'.1, h''.1⟩

theorem bytes_ok (r : Record) (h : r.kref.length < 256) : ∃ b, r.bytes = .ok b :=
  ⟨_, by rw [Record.bytes, put8_eq_ok.2 ⟨h, rfl⟩]; rfl⟩

end Sylvanite.Pw.Harden.Sync
