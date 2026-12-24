import MoulinMajority.WithoutKeyFile.Proof.RealNBytes
import MoulinMajority.WithoutKeyFile.Proof.RealNMoves
open MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.WithoutKeyFile.ByteMove.Tie
noncomputable section
namespace MoulinMajority.ByteMove.Tie
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile MoulinMajority.WithoutKeyFile.Approvals.Core
open MoulinMajority.WithoutKeyFile.Approvals (honest)
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {d d' : Transcript G} {key key' : KeyInfo} {j j' : Party G}

theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.numbers_rid {w : World G} (h : Numbers w d key) (h' : Numbers w d' key') (e : key.runNo = key'.runNo) :
    ∃ I, d.sid = some I ∧ d'.sid = some I := by
  obtain ⟨I, a, m, n, -⟩ := h
  obtain ⟨I', a', -, n', -⟩ := h'
  obtain rfl := (List.idxOf_inj m).1 (n.symm.trans (e.trans n'))
  exact ⟨I, a, a'⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.numbers_mono {w w' : World G} (u : Numbers w d key) (h : w.committed <+: w'.committed) : Numbers w' d key := by
  obtain ⟨I, m, a, b, c⟩ := u; obtain ⟨t, e⟩ := h
  have l : key.runNo ≤ w.committed.length := by rw [b]; simpa using List.idxOf_le_length (a := I) (l := w.committed.map (·.1))
  refine ⟨I, m, ?_, ?_, ?_⟩
  · rw [← e, List.map_append]; exact List.mem_append_left _ a
  · rw [← e, List.map_append, List.idxOf_append_of_mem a]; exact b
  · rw [← e, List.take_append_of_le_length l]; exact c
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.rid_tail {t : Task G} {r : Broadcast G} {past} (l : past.length + 1 = lastAt t) :
    (⟨t, past⟩ : Transcript G).sid = (⟨t, r :: past⟩ : Transcript G).sid := by
  cases past with
  | nil => cases t <;> cases l
  | cons x past => simp only [Transcript.sid, List.getLast?_cons_cons]
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.stored_same {z : GameState G} (hG : G.Ok) (i : Sane z) (h : Stored z.2.tags j d key) (h' : Stored z.2.tags j' d' key')
    {I} (e : d.sid = some I) (e' : d'.sid = some I) : ∃ t r r' past, d = ⟨t, r :: past⟩ ∧ d' = ⟨t, r' :: past⟩ ∧
      past.length + 1 = lastAt t ∧ ∀ n ∈ t.parties ∪ t.receivers, r.list n = r'.list n := by
  obtain ⟨t, _⟩ := d
  obtain ⟨t', _⟩ := d'
  obtain rfl : t = t' := rid_task e (e.trans e'.symm)
  obtain ⟨r, past, rfl, l, v⟩ := h.heard
  obtain ⟨r', past', rfl, l', v'⟩ := h'.heard
  have one (n) (m : n ∈ honest t) : past = past' ∧ r.list n = r'.list n := by
    obtain ⟨τ, mτ, a, b, c⟩ := v n m
    obtain ⟨τ', mτ', a', b', c'⟩ := v' n m
    obtain rfl := i.uniq τ mτ τ' mτ' (a.trans a'.symm) (by rw [b, b', rid_tail l, rid_tail l', e, e'])
      (b ▸ stores_tries h.puts.1) (by rw [b, b']; exact Nat.succ.inj (l.trans l'.symm))
    exact ⟨congrArg (·.past) (b.symm.trans b'), c.symm.trans ((i.const τ mτ (by rw [b]; exact l) _ _).trans c')⟩
  obtain rfl := (one j h.seat).1
  exact ⟨t, r, r', past, rfl, rfl, l, fits_honest hG h.ok (h.puts.2.2 r rfl) (h'.puts.2.2 r' rfl) fun n m => (one n m).2⟩

def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Traced (σ : Mach G) (x : Party G × Bytes × KeyInfo × (Party G → ℕ)) : Prop := ∃ d rid, Trail σ d.task rid d.past x.2.1 ∧
  Stored (lt σ).tags x.1 d x.2.2.1 ∧ Numbers (wd σ) d x.2.2.1
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Traced.mono {x} (h : Traced σ x) (u : (lg σ).hashes ⊆ (lg σ').hashes) (v : Lasts σ.1.1 σ'.1.1) : Traced σ' x :=
  let ⟨d, rid, a, b, c⟩ := h; ⟨d, rid, a.mono u, b.mono v.tags, numbers_mono c v.passed⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.of_number (hG : G.Ok) (F : Firm k g s σ) (i : Sane σ.1.1) {x y} (h : Traced σ x) (h' : Traced σ y)
    (e : x.2.2.1.runNo = y.2.2.1.runNo) : x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 := by
  obtain ⟨j, name, key, _⟩ := x
  obtain ⟨j', name', key', _⟩ := y
  obtain ⟨d, rid, a, b, c⟩ := h
  obtain ⟨d', rid', a', b', c'⟩ := h'
  obtain ⟨I, u, u'⟩ := numbers_rid c c' e
  obtain ⟨t, r, r', past, rfl, rfl, l, v⟩ := stored_same hG i b b' u u'
  dsimp only at *
  obtain rfl : rid = rid' := by
    obtain ⟨r₀, p⟩ : ∃ r₀, past.getLast? = some r₀ := by
      cases past with
      | nil => cases t <;> cases l
      | cons x past => exact ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil x past)⟩
    cases a with | view a _ _ => ?_
    cases a' with | view a' _ _ => ?_
    exact rid_ext a.rid_len a'.rid_len ((a.first r₀ p).symm.trans (a'.first r₀ p))
  have p : Parsed t rid past.length r := by cases a with | view _ p _ => exact p
  have p' : Parsed t rid past.length r' := by cases a' with | view _ p _ => exact p
  have bytes := last_bytes b.ok l p p' v
  refine ⟨a.same F a' (by rw [List.map_cons, List.map_cons, bytes]), ?_⟩
  have list : r.list = r'.list := by
    obtain ⟨-, cs, p₁, p₂⟩ := p
    obtain ⟨-, cs', p₁', p₂'⟩ := p'
    rw [← bytes, p₁] at p₁'
    cases p₁'; exact p₂.trans p₂'.symm
  obtain ⟨_, _, ⟨⟩, q⟩ := b.puts.2.1
  obtain ⟨_, _, ⟨⟩, q'⟩ := b'.puts.2.1
  obtain ⟨-, -, -, -, n⟩ := c
  obtain ⟨-, -, -, -, n'⟩ := c'
  cases t with
  | keygen ρ =>
    rw [← list] at q'
    cases key; cases key'
    obtain rfl := e
    obtain rfl := n.1.trans n'.1.symm
    obtain rfl := n.2.trans n'.2.symm
    obtain rfl := q.1.trans q'.1.symm
    obtain rfl := q.2.trans q'.2.symm
    rfl
  | batch => exact n.elim
  | reshare => rw [n, n', e]
end MoulinMajority.ByteMove.Tie
