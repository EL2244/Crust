import Refine.MoulinMajorityFull.Proof.ReshareLast
import Refine.MoulinMajorityFull.Proof.ReshareRounds
import Refine.MoulinMajorityFull.Proof.ReshareRows
import Refine.MoulinMajorityFull.Proof.ReshareRowsReads
open _root_.Rust MoulinMajority MoulinMajority.ResharingField
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem meets_game_bind {T L β γ : Type} {Y : Tables} {line : L → Line} {kind : T → Halt → Prop}
    {c : Aeneas.Std.Result (T × L)} {p : Prg γ} {f : γ → Prg β} {l : Line} {R₁ : T → L → γ → Prop} {R : T → L → β → Prop}
    (h : Meets Y line kind c p l R₁) (hok : ∀ t L' a, R₁ t L' a → Meets Y line kind (.ok (t, L')) (f a) (line L') R) :
    Meets Y line kind c (p >>= f) l R := by
  have e : c = c >>= fun x => .ok (x.1, x.2) := (bind_pure c).symm
  rw [e]
  exact meets_bind h hok (fun t L' h hk => ⟨t, rfl, hk⟩)

theorem echoRound_last (hok : G.Ok) {H : Here G} (ht : H.l.task.Ok) (htr : H.l.attempts = 0) (hn0 : H.l.n ≠ 0) (w : String)
    (S' T' : List (Party G)) (x : Form) (hfl : H.l.task.rounds.getD H.l.n [] = [.echo w S' T' x])
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : ∀ kept, FieldIs H.l.task H.l.n kept c (.echo w S' T' x)) (hxl : x.length ≤ 4)
    (hS : H.l.party ∈ S') (hT : H.l.party ∉ T') (hT'nd : T'.Nodup) (hT'len : T'.length ≤ 256)
    (hkeys : ∀ j ∈ T', j ≠ H.l.party → (H.keys j).length = 64)
    {b : Message G} {e : alloc.vec.Vec U8} (he : bytes e.val = MoulinMajority.pack x (b.entry H.l.party)) (hx : x.size ≤ 2 ^ 20)
    (echo : Finset (Party G)) (lists : Bool) (hk : H.l.task.slots = 0) (hw : w ≠ "gv" := by decide) :
    Round X.toTables fs (vecOne e) H b echo lists false .other ∧ FormFits fs H .other ∧ ¬ HasReply (H.staged .other) := by
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [.echo w S' T' x] := by rw [Coordinator.Again.fields_of htr, hfl]
  have hent : (Field.echo w S' T' x : MoulinMajority.Field G).entry H.l.task H.l.party = x := by simp [Field.entry]
  have hone : ∀ {i : ℕ} {f : MoulinMajority.Field G}, [Field.echo w S' T' x][i]? = some f → i = 0 ∧ f = .echo w S' T' x := by
    intro i f h
    rcases i with _ | i
    · simp at h; exact ⟨rfl, h.symm⟩
    · simp at h
  have hy : Yields X.toTables (H.entry b (.echo w S' T' x)) (MoulinMajority.pack x (b.entry H.l.party)) := by
    simp only [Here.entry, hent]
    exact gives_pure (X := X.toTables) _
  have hsent : ∀ i (hi : i < fs.val.length) f, (H.staged .other).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
      Yields X.toTables ((H.staged .other).entry b f)
        (bytes ((vecOne e).val[i]'(by simp [vecOne_val, hfs] at hi ⊢; omega)).val) := by
    intro i hi f hf _
    rw [hf0, hF] at hf
    obtain ⟨rfl, rfl⟩ := hone hf
    rw [staged_entry]
    simpa [vecOne_val, he] using hy
  have hfacts : EntryFacts H .other := by
    refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
  refine ⟨?_, ?_, ?_⟩
  · refine round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs]; exact .cons (hc false) .nil⟩
      (by simp [vecOne_val, hfs]) hsent hfacts ?_ ?_
      (named_plain (kept := false) (by rw [hf0, hF, hfs]; exact .cons (hc false) .nil) rfl (by rw [hf0, hF]; simp [hw.symm]))
    · intro i f hf _ _ _
      rw [hf0, hF] at hf
      obtain ⟨rfl, rfl⟩ := hone hf
      refine ⟨hn0, fun j hj => ?_⟩
      simp only [Field.targets] at hj
      obtain ⟨hne, hj⟩ := (hT'nd.mem_erase_iff).1 hj
      exact hkeys j hj hne
    · intro cr i hi w' xf hf
      rw [hf0, hF] at hf
      obtain ⟨-, h⟩ := hone hf
      cases h
  · have hall := allParties_length_le hok ht
    have hlen : ∀ c' ∈ fs.val, c'.entry.val.length = x.length ∧ c'.other_entry.val.length = x.length := by
      intro c' hc'
      rw [hfs, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨-, -, -, -, h1, h2, -⟩ := hc false
      exact ⟨by simpa using h1.length_eq, h2.length_eq⟩
    have htag : tagCount H.l.task H.l.party (.echo w S' T' x) ≤ 256 := by
      simp only [tagCount, Field.targets]
      have := List.length_erase_le (l := T') (a := H.l.party)
      omega
    refine ⟨by scalar_tac, fun c' hc' => ?_, by simp [hf0, hF], ?_⟩
    · obtain ⟨h1, h2⟩ := hlen c' hc'
      rw [h1, h2]
      have : (allParties H.l.task).length * (x.length + x.length + 33) ≤ 256 * 41 := Nat.mul_le_mul hall (by omega)
      scalar_tac
    · rw [hf0, hF]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, staged_size]
      have hsize : entrySize H.l H.l.party (.echo w S' T' x : MoulinMajority.Field G) = x.size := by
        have := entry_length X.toTables H b (.echo w S' T' x) (by simpa [Field.senders] using hS) (by simp) (by simp)
          (by simp) (by simp) hy
        rw [← this, Byte.pack_length]
      rw [if_pos (by simpa [Field.senders] using hS), hsize]
      scalar_tac
  · unfold HasReply
    rw [hf0, hF]
    simp [hT, hk]

theorem rows_last (hok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {i : Party G} {keep : OutputShares} {x : link.Link}
    {H : Here G} (hx : LinkRel .committed x H) (hA : ReshareAt H S key ρ i 5) (hi : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).parties)
    {r : KP × ResharingField.Kq} {v : alloc.vec.Vec wire.Field} (hv : resharing.rows = ok v)
    {entry : alloc.vec.Vec U8}
    (he : bytes entry.val = MoulinMajority.pack [(false, 16), (true, 32)] (((rowsSent (.reshare S key ρ) i r).body keep).entry i)) :
    Meets X.toTables (·.line) endKind
      (do let v' ← x.last (alloc.vec.Vec.deref v) (vecOne entry); ok (core.result.Result.Ok v', x))
      ((lateRound (partyRole X.K) keep (rowsSent (.reshare S key ρ) i r)).run H) x.line
      fun r' x' w => ∃ b, r' = .Ok b ∧ x' = x ∧ ∃ m, w.1 = .last m ∧ m = bytes b.val ∧
        w.2 = sentRun H ((rowsSent (.reshare S key ρ) i r).body keep) (rowsSent (.reshare S key ρ) i r).echo
          (rowsSent (.reshare S key ρ) i r).lists false .other := by
  have ht : H.l.task = .reshare S key ρ := hA.task
  have hme : H.l.party = i := hA.me
  have hok' : (Task.reshare S key ρ : MoulinMajority.Task G).Ok := ht ▸ hA.ok
  have hnew : (Task.reshare S key ρ : MoulinMajority.Task G).receivers ≠ ∅ := fun h => hok'.2.2.2.2.2.ne_empty h
  have hs := rows_from_spec (G := G)
  rw [hv] at hs
  obtain ⟨c, hvc, -, hc⟩ := (spec_ok _).1 hs
  have hfl : H.l.task.rounds.getD H.l.n [] = [rowsEcho H.l.task] := by rw [ht, hA.count]; exact reshare_round5 S key ρ
  have hall : allParties H.l.task = H.l.task.partyList ++ H.l.task.receiverList := rfl
  have hS : H.l.party ∈ H.l.task.partyList ++ H.l.task.receiverList := by
    rw [hme, ht]; exact List.mem_append_left _ ((Finset.mem_sort _).2 hi)
  have hT : H.l.party ∉ H.l.task.receiverList := by
    rw [hme, ht]; exact olds_news_disjoint hok' ((Finset.mem_sort _).2 hi)
  obtain ⟨hF, hfit, hno⟩ := echoRound_last hok hA.ok hA.attempts (by rw [hA.count]; omega) "rows" (H.l.task.partyList ++ H.l.task.receiverList)
    H.l.task.receiverList [(false, 16), (true, 32)] hfl hvc (fun kept => hc H.l.task H.l.n kept (by rw [ht]; exact hnew)) (by decide)
    hS hT (Finset.sort_nodup _ _) (le_trans (by rw [hall]; simp) (allParties_length_le hok hA.ok))
    (fun j hj hne => hA.keys j (by rw [hall]; exact List.mem_append_right _ hj) hne)
    (b := (rowsSent (.reshare S key ρ) i r).body keep) (by rw [hme]; exact he) (by decide)
    (rowsSent (.reshare S key ρ) i r).echo (rowsSent (.reshare S key ρ) i r).lists (by rw [ht]; rfl)
  exact last_meets hok hx.1 hA.ok hA.np hA.small (sn := rowsSent (.reshare S key ρ) i r) hF hfit hno

end Refine.MoulinMajorityFull
