import MoulinHelped.Proof.Blame.LateRule
import MoulinHelped.Proof.Fast.NameWait
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
namespace Fast.Name
variable {G : Setup} {β : Type}

def ShortDoor (t : Task G) (g : Oracles) (o : Party G → OutputShares) (fr : Frame G) (v : View G) (x : Party G → Coordinator G (Response G)) (new : Bool)
    (c : Party G → ℕ) (q : Party G → PostCommit G Unit) (m : CoordRuns G) (z : St (later G g)) : Prop :=
  Gives (strict G g) (gather (t.among t.signers) v new x) m z fun y m' z' => m.Le m' ∧
    (∀ j ∈ (t.parties \ t.signers) \ G.corrupt, Framed o j fr m' z'.2.1) ∧ ∃ said, Heard (t.among t.signers) new y said m' ∧
      ∀ j ∈ t.signers \ G.corrupt, Went g o fr j new (q j) (if new then (y.2.2 j).2 else c j) (said j) m' z'.2.1
def Along (t : Task G) (g : Oracles) : PostCommit G β → (Party G → PostCommit G Unit) → Prop
  | .ask x k, q => Along t g (k (x.at g)) q
  | .send _ k, q => ∃ k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G Unit,
      (∀ j ∈ t.signers \ G.corrupt, ∃ f, (q j).run g = .send f (k' j)) ∧ ∀ r, Along t g (k r 0) fun j => k' j r 0
  | _, q => ∀ j ∈ t.signers \ G.corrupt, ∀ f k, (q j).run g ≠ .send f k
def AlongShort : Prop := ∀ (G : Setup) (t : Task G) (g : Oracles) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (msg : Bytes),
  Along t g (fastSigning t i p ts msg) fun j => fastSigning t j p ts msg
def ShortCovers : Prop := ∀ (G : Setup) (t : Task G) (j : Party G) (p q : ReadyBatch) (ts : List ℕ) (msg : Bytes),
  p.Covers q → (∀ τ ∈ ts, p.image τ ≠ none) → fastSigning t j q ts msg = fastSigning t j p ts msg

variable {t : Task G} {g : Oracles} {o : Party G → OutputShares} {fr : Frame G} {m m' : CoordRuns G} {z z' : St (later G g)} {s s' : State G}
  {j : Party G}

theorem door_onward (hk : (t.among t.signers).parties = t.signers) (r : Broadcast G) (plus : Party G → Vals) {c : Party G → ℕ}
    {k : Party G → Broadcast G → (Party G → Vals) → PostCommit G Unit} (hF : ∀ j ∈ t.parties \ G.corrupt, Framed o j fr m z.2.1)
    (hw : ∀ j ∈ t.signers \ G.corrupt, Waiting fr j (c j) (k j) m z.2.1) :
    ShortDoor t g o fr { broadcast := r } (fun j => move (.online (.fastNext (c j) r (plus j)))) false c (fun j => k j r 0) m z := by
  have hK (j) (hj : j ∈ (t.among t.signers).parties \ G.corrupt) : j ∈ t.signers \ G.corrupt := hk ▸ hj
  have hO (j) (hj : j ∈ t.signers \ G.corrupt) : j ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨t.keepers_old (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  refine (Gives.gather (t := t.among t.signers) (μ := strict G g)
    (fun m z => ∀ j ∈ (t.parties \ t.signers) \ G.corrupt, Framed o j fr m z.2.1)
    (fun j m z => Framed o j fr m z.2.1 ∧ Waiting fr j (c j) (k j) m z.2.1)
    (fun j y m z => Went g o fr j false (k j r 0) (c j) y.1 m z.2.1)
    (fun j hj m z hI hP => Gives.visit_late (Gives.after_mem fun u hu => ?_))
    (fun m m' z z' hf le hI => ⟨fun j hj => (hI j hj).keep (spares_free hf) le.2.1 fun _ _ h => h, fun j _ y h => h.free hf le⟩)
    (fun j hj => hF j (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_sdiff.1 hj).1).1, (mem_sdiff.1 hj).2⟩))
    (fun j hj => ⟨hF j (hO j (hK j hj)), hw j (hK j hj)⟩)).mono fun y m' z' h =>
      ⟨h.1, h.2.1, h.2.2.imp fun said h => ⟨h.1, fun j hj => h.2 j (hk.symm ▸ hj)⟩⟩
  obtain ⟨hFj, hc, ⟨a, ha, hs, hl⟩, hwj⟩ := hP
  have sp := spares_answer_mem (g := g) (.fastNext (c j) r (plus j)) z.2.1 u hu
  rw [answer_onward, ha, hwj] at hu
  have ne (y) (hy : y ∈ fr) (_ : y.1 j ∈ m.online) : ¬ (y.1 j = c j) := fun e => by
    obtain ⟨-, a₁, h₁, -, h₂, -⟩ := hFj y hy
    rw [e, ha] at h₁; cases h₁
    exact (hl y hy).ne (by rw [h₂])
  have hj' : j ∈ t.signers := (mem_sdiff.1 (hK j hj)).1
  refine ⟨CoordRuns.le_append .., fun j' hj'' => (hI j' hj'').other sp (List.subset_append_left _ _) ha
      (hs ▸ fun e => (mem_sdiff.1 (mem_sdiff.1 hj'').1).2 (e ▸ hj')),
    .inr ⟨hFj.keep sp (List.subset_append_left _ _) ne,
      brief_went (plus j) (k j r 0) (onward_get ha r) hs (fun y hy => (hl y hy).trans (Nat.lt_succ_self _))
        (List.mem_append_left _ hc) u hu⟩,
    fun j' _ jne => ⟨fun h => ⟨h.1.other sp (List.subset_append_left _ _) ha (hs ▸ jne.symm),
      h.2.other sp (List.subset_append_left _ _) ha (hs ▸ jne.symm)⟩,
      fun _ h => h.other sp (List.subset_append_left _ _) ha (hs ▸ jne.symm)⟩⟩
theorem door_brief (covers : ShortCovers) (hk : (t.among t.signers).parties = t.signers) {d : Transcript G} {pool : ReadyBatch} {c : Party G → ℕ}
    (ts : List ℕ) (msg : Bytes) (plus : Party G → Vals) (hd : d.task = t) (hts : ∀ τ ∈ ts, pool.image τ ≠ none)
    (rest : ∀ j ∈ t.parties \ G.corrupt, Primed o d j (c j) pool m z.2.1) :
    ShortDoor t g o (some (c, d, pool.left ts)) {} (fun j => move (.online (.fastSign (c j) ts msg (plus j)))) true c
      (fun j => fastSigning t j pool ts msg) m z := by
  have hK (j) (hj : j ∈ (t.among t.signers).parties \ G.corrupt) : j ∈ t.signers \ G.corrupt := hk ▸ hj
  have hO (j) (hj : j ∈ t.signers \ G.corrupt) : j ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨t.keepers_old (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  have left (j) (h : Rests o d j (c j) (some pool) m z.2.1) : Rests o d j (c j) (some (pool.left ts)) m z.2.1 := by
    obtain ⟨hc, a, ha, h1, h2, h3, h4 | h4 | ⟨p, q, hp, h4, hq⟩⟩ := h
    · exact ⟨hc, a, ha, h1, h2, h3, .inl h4⟩
    · exact ⟨hc, a, ha, h1, h2, h3, .inr (.inr ⟨_, _, rfl, h4, Pool.Covers.of_left (ReadyBatch.Covers.refl pool) ts⟩)⟩
    · cases hp; exact ⟨hc, a, ha, h1, h2, h3, .inr (.inr ⟨_, _, rfl, h4, Pool.Covers.of_left hq ts⟩)⟩
  refine (Gives.gather (t := t.among t.signers) (μ := strict G g)
    (fun m z => ∀ j ∈ (t.parties \ t.signers) \ G.corrupt, Rests o d j (c j) (some (pool.left ts)) m z.2.1)
    (fun j m z => Primed o d j (c j) pool m z.2.1)
    (fun j y m z => Went g o (some (c, d, pool.left ts)) j true (fastSigning t j pool ts msg) y.2.2 y.1 m z.2.1)
    (fun j hj m z hI hP => Gives.visit_late (Gives.after_mem fun u hu => ?_))
    (fun m m' z z' hf le hI => ⟨fun j hj => (hI j hj).keep (spares_free hf) le.2.1 (hI j hj).1, fun j _ y h => h.free hf le⟩)
    (fun j hj => left j ((rest j (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_sdiff.1 hj).1).1, (mem_sdiff.1 hj).2⟩)).resolve_right
      fun ⟨hk', _⟩ => (mem_sdiff.1 (mem_sdiff.1 hj).1).2 (hd ▸ hk')))
    (fun j hj => rest j (hO j (hK j hj)))).mono fun y m' z' h =>
      ⟨h.1, fun j hj y hy => by cases hy; exact h.2.1 j hj, h.2.2.imp fun said h => ⟨h.1, fun j hj => h.2 j (hk.symm ▸ hj)⟩⟩
  have hj' : j ∈ t.signers := (mem_sdiff.1 (hK j hj)).1
  have sp := spares_answer_mem (g := g) (.fastSign (c j) ts msg (plus j)) z.2.1 u hu
  obtain ⟨a, ha, hs, hkept⟩ : ∃ a, z.2.1.runs[c j]? = some a ∧ a.party = j ∧ ((c j ∈ m.online ∧ a.transcript = d ∧ a.own.2 = o j ∧
      ∃ q, a.result = some (some q) ∧ pool.Covers q) ∨ a.result = none ∨ a.result = some none) := by
    rcases hP with ⟨hc, a, h1, h2, h3, h4, h5 | h5 | ⟨p, q, hp, h5, hq⟩⟩ | ⟨-, o₀, hc, a, h1, h2, -, -, h5 | h5 | ⟨p, q, hp, -, -⟩⟩
    · exact ⟨a, h1, h2, .inr (.inl h5)⟩
    · exact ⟨a, h1, h2, .inl ⟨hc, h3, h4, pool, h5, .refl _⟩⟩
    · cases hp; exact ⟨a, h1, h2, .inl ⟨hc, h3, h4, q, h5, hq⟩⟩
    · exact ⟨a, h1, h2, .inr (.inl h5)⟩
    · exact ⟨a, h1, h2, .inr (.inr h5)⟩
    · cases hp
  have helpers (j') (hj'' : j' ∈ (t.parties \ t.signers) \ G.corrupt) : j' ≠ a.party := fun e =>
    (mem_sdiff.1 (mem_sdiff.1 hj'').1).2 (by rw [e, hs]; exact hj')
  have le := List.subset_append_left m.online (List.Ico z.2.1.runs.length u.2.runs.length)
  rw [answer_brief, ha] at hu
  dsimp only at hu
  have quiet (e : u = (.quiet, z.2.1)) : Went g o (some (c, d, pool.left ts)) j true (fastSigning t j pool ts msg) z.2.1.runs.length u.1
      { m with prep := m.prep ++ List.Ico z.1.runs.length z.1.runs.length, online := m.online ++ List.Ico z.2.1.runs.length u.2.runs.length }
      u.2 := .inl ⟨rfl, by rw [e]⟩
  refine ⟨CoordRuns.le_append .., fun j' h => (hI j' h).other sp le ha (helpers j' h).symm, ?_,
    fun j' _ jne => ⟨fun h => h.other sp le ha (hs ▸ jne.symm), fun _ h => h.other sp le ha (hs ▸ jne.symm)⟩⟩
  rcases hkept with ⟨hc, hd', ho, q, kept, hq⟩ | kept | kept
  rotate_left
  · rw [kept, fixed_pure, PMF.mem_support_pure_iff] at hu
    exact quiet hu
  · rw [kept, fixed_pure, PMF.mem_support_pure_iff] at hu
    exact quiet hu
  rw [kept] at hu
  dsimp only at hu
  split_ifs at hu with hop
  swap
  · rw [fixed_pure, PMF.mem_support_pure_iff] at hu
    exact quiet hu
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have sbr := spares_brief (g := g) _ _ _ _ u hu
  have len : (z.2.1.briefed (c j) a q ts msg).runs.length = z.2.1.runs.length + 1 := by simp [State.briefed]
  have hN : z.2.1.runs.length ∈ List.Ico z.2.1.runs.length u.2.runs.length :=
    List.Ico.mem.2 ⟨le_rfl, by have := sbr.1.2.2; omega⟩
  have getc : u.2.runs[c j]? = some (a.left q ts) := by
    refine sbr.get (Nat.ne_of_lt lt) ?_
    exact (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt)
  refine .inr ⟨fun y hy => ?_, ?_⟩
  · cases hy
    exact ⟨List.mem_append_left _ hc, a.left q ts, getc, hs, hd', ho, .inr (.inr ⟨_, _, rfl, rfl, hq.left ts⟩)⟩
  · have go : Going (some (c, d, pool.left ts)) j z.2.1.runs.length ((fastSigning a.transcript.task a.party q ts msg).run g) u.1
        { m with prep := m.prep ++ List.Ico z.1.runs.length z.1.runs.length, online := m.online ++ List.Ico z.2.1.runs.length u.2.runs.length }
        u.2 :=
      brief_went (plus j) (fastSigning a.transcript.task a.party q ts msg) (briefed_get ..) hs
        (fun y hy => by cases hy; simp [OnlineRun.short, hd']) (List.mem_append_right _ hN) u hu
    rwa [hd', hd, hs, covers _ _ _ _ _ _ _ hq hts] at go
theorem brief_rule (hk : (t.among t.signers).parties = t.signers) (i : Party G) {S : Finset (Party G)}
    (hS : t.parties ⊆ S) (p : PostCommit G β) : ∀ {v x new c q m z}, ShortDoor t g o fr v x new c q m z → Along t g p q →
    (new = false ∨ ∃ s k, p.run g = .send s k) →
    Gives (strict G g) (fastSession t i S p v x new c) m z fun y m' z' => m.Le m' ∧ (∀ f ∈ y, f.HoldsIn t S m') ∧
      (y = none → ∀ j ∈ t.parties \ G.corrupt, Framed o j fr m' z'.2.1) := by
  have hS' : (t.among t.signers).parties ⊆ S := by rw [hk]; exact t.keepers_old.trans hS
  have hK (j) (hj : j ∈ (t.among t.signers).parties \ G.corrupt) : j ∈ t.signers \ G.corrupt := hk ▸ hj
  have hK' (j) (hj : j ∈ t.signers \ G.corrupt) : j ∈ (t.among t.signers).parties \ G.corrupt := hk.symm ▸ hj
  have split_seat (j) (hj : j ∈ t.parties \ G.corrupt) : j ∈ t.signers \ G.corrupt ∨ j ∈ (t.parties \ t.signers) \ G.corrupt := by
    by_cases h : j ∈ t.signers
    · exact .inl (mem_sdiff.2 ⟨h, (mem_sdiff.1 hj).2⟩)
    · exact .inr (mem_sdiff.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, h⟩, (mem_sdiff.1 hj).2⟩)
  have last {v x c q m z} (door : ShortDoor t g o fr v x false c q m z) (along : ∀ j ∈ t.signers \ G.corrupt, ∀ f k, (q j).run g ≠ .send f k) :
      Gives (strict G g) (gather (t.among t.signers) v false x >>= fun y => pure (if (sortMessages (t.among t.signers) y.2.1 (fun _ => True) S).disputes ≠ []
        then some ({ disputes := (sortMessages (t.among t.signers) y.2.1 (fun _ => True) S).disputes } : Finding G) else none)) m z
        fun (y : Option (Finding G)) m' z' => m.Le m' ∧ (∀ f ∈ y, f.HoldsIn t S m') ∧ (y = none → ∀ j ∈ t.parties \ G.corrupt, Framed o j fr m' z'.2.1) := by
    refine Gives.bind (door.mono fun y m₁ z₁ ⟨le, hH, said, hd, went⟩ => Gives.pure ⟨le, fun f hf => ?_, fun _ j hj => ?_⟩)
    · split_ifs at hf
      swap
      · cases hf
      cases hf
      refine Finding.holdsIn_of rfl ⟨fun _ h => by simp at h, pairs_true (due := fun _ => True) hd (fun j hj i e => ?_) hS', ⟨List.nodup_nil, fun _ h => by simp at h⟩,
        fun _ h => by simp at h⟩
      rcases went j (hK j hj) with h | ⟨-, h⟩
      · cases h.1
      · rw [h.quiet (along j (hK j hj))] at e; cases e
    · rcases split_seat j hj with h | h
      · rcases went j h with h' | ⟨hF, -⟩
        · cases h'.1
        · exact hF
      · exact hH j h
  induction p with
  | ask y k ih =>
    intro v x new c q m z door along first
    rw [fastSession]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ door along first
  | send s k ih =>
    intro v x new c q m z door along _
    obtain ⟨k', hk', along'⟩ := along
    rw [fastSession]
    refine Gives.bind (door.mono fun y m₁ z₁ ⟨le, hH, said, hd, went⟩ => ?_)
    dsimp only
    have sent (j) (hj : j ∈ t.signers \ G.corrupt) : (new = true ∧ said j = .quiet) ∨ (Framed o j fr m₁ z₁.2.1 ∧ (∃ b, said j = .sent b) ∧
        Waiting fr j (if new then (y.2.2 j).2 else c j) (k' j) m₁ z₁.2.1) := by
      obtain ⟨f, hf⟩ := hk' j hj
      rcases went j hj with h | ⟨hF, h⟩
      · exact .inl h
      · rw [hf] at h; exact .inr ⟨hF, h⟩
    have on (h0 : ¬ (sortMessages (t.among t.signers) y.2.1 Sends S).Nonempty) (j) (hj : j ∈ t.signers \ G.corrupt) :=
      (sent j hj).resolve_left fun h => (taken_none hd h0 (hK' j hj)).2.1 h.2
    have frames (h0 : ¬ (sortMessages (t.among t.signers) y.2.1 Sends S).Nonempty) (j) (hj : j ∈ t.parties \ G.corrupt) : Framed o j fr m₁ z₁.2.1 :=
      (split_seat j hj).elim (fun h => (on h0 j h).1) (hH j)
    split
    next h0 =>
      refine Gives.pure ⟨le, fun f hf => ?_, nofun⟩
      cases hf
      refine Finding.holdsIn_of rfl ?_
      have := taken_holds (due := Sends) hd (fun j hj => ?_) hS'
      · rwa [Task.among_home] at this
      rcases sent j (hK j hj) with h | ⟨-, ⟨b, h⟩, -⟩
      · exact .inl h
      · rw [h]; exact .inr (.inr ⟨rfl, nofun, nofun⟩)
    next h0 =>
      split
      · exact Gives.pure ⟨le, nofun, fun _ => frames h0⟩
      · have hw (j) (hj : j ∈ t.signers \ G.corrupt) :
            Waiting fr j ((if new = true then fun x => (y.2.2 x).2 else c) j) (k' j) m₁ z₁.2.1 := by
          cases new <;> exact (on h0 j hj).2.2
        exact (ih { sum := y.1.sum } 0 (door_onward hk { sum := y.1.sum } y.1.plus (frames h0) hw) (along' _) (.inl rfl)).mono
          fun y' m' z' h => ⟨le.trans h.1, h.2⟩
  | done b =>
    rintro v x new c q m z door along (rfl | ⟨s, k, e⟩)
    · exact last door along
    · cases e
  | fail =>
    rintro v x new c q m z door along (rfl | ⟨s, k, e⟩)
    · exact last door along
    · cases e
end Fast.Name
end MoulinHelped
