import Ml87.Glaze.Groups.Proof.Wire.HonestGo
import Ml87.Glaze.Groups.Proof.Engine.HonestSeats
import Ml87.Glaze.Groups.Statement.DriverWire
-- A copy of `Ml87.Glaze.Joined.Proof.Wire.HonestNet` for keys on small groups.
/-! # Rounds of honest members on real messages -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire.Honest
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Outputs Echo Task Sent lawD)
open MoulinUnaided.EngineWire (Suite Parties Message wire between)
open MoulinUnaided.EngineWire.Witness (flatStream answerTo nonces tagsFor entryFor_map)
open Glaze.Game.OnWire (limits)
variable [Cap] {Γ : Setting} {Φ : Suite (setup Γ ∅)} {α β : Type} {r : ℕ} {s : Crs (setup Γ ∅)} {T : Finset (Party Γ.ρ)} {B : Order Γ} {bad : Party Γ.ρ → Prop}

variable (Φ) in
structure Stand where (D : Channel Γ ∅) (p : Parties (setup Γ ∅)) (o : List (Outputs (setup Γ ∅))) (z : Tossing Φ)
def Stand.pack (u : Stand Φ) (K : MoulinUnaided.EngineWire.Handle (setup Γ ∅) → Option Φ.K) : Played Φ := (u.D, (u.p, u.o), (fun _ _ _ => default, u.z), K)
variable (r s) in
/-- The move can give `y` and lead from `u` to `u'`. -/
def Does (x : Act Φ) (u : Stand Φ) (y : x.Reply) (u' : Stand Φ) : Prop := ∀ K, Plainly K → ∃ K', Plainly K' ∧ (y, u'.pack K') ∈ (play r s x (u.pack K)).support
variable {u u' u'' : Stand Φ} {z z' : Record Φ}
theorem does_of {x : Act Φ} {y} (g : Go r s ((x.on (F := bare _) ()).serve (wire limits s.W) u.D) (u.p, u.o) u.z (y, u'.D) (u'.p, u'.o) u'.z) : Does r s x u y u' := fun K k =>
  let ⟨K', k', m⟩ := g (fun _ _ _ => default) K k
  ⟨K', k', by
    rw [show u.pack K = packed (u.D, u.p, (fun _ _ _ => default, u.z), K) u.o from rfl, play_eq]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, rfl⟩⟩
variable (r s) in
/-- What holds of the runs goes on. -/
def Flow (u u' : Stand Φ) : Prop := Sound r s u.D (sheet u.p) → Sound r s u'.D (sheet u'.p) ∧
  ∀ (c : ℕ) a, u.p.runs[c]? = some a → ∃ b, u'.p.runs[c]? = some b ∧ a.dg.2 <:+ b.dg.2 ∧ ∀ σ, Stands (rules r) s σ a → Stands (rules r) s σ b
theorem Flow.refl : Flow r s u u := fun h => ⟨h, fun _ a q => ⟨a, q, List.suffix_refl _, fun _ => id⟩⟩
theorem Flow.trans (h : Flow r s u u') (h' : Flow r s u' u'') : Flow r s u u'' := fun o => ⟨(h' (h o).1).1, fun c a q =>
  let ⟨b, q₁, l₁, k₁⟩ := (h o).2 c a q; let ⟨d, q₂, l₂, k₂⟩ := (h' (h o).1).2 c b q₁; ⟨d, q₂, l₁.trans l₂, fun σ v => k₂ σ (k₁ σ v)⟩⟩
theorem tied_support {p : PMF α} {p' : PMF β} {q : α → β → Prop} {P : α → Prop} (h : Tied q p p') (e : ∀ a b, q a b → P a) {a} (ha : a ∈ p.support) : P a := by
  have := h (fun a => ind (¬ P a)) (fun _ => 0) fun a _ b _ v => (ind_neg (not_not.2 (e a b v))).le
  rw [mean_const, nonpos_iff_eq_zero, mean_ind_eq_zero] at this
  exact not_not.1 (this a ha)
theorem Does.flow (ok : Γ.OnLines) {x : Act Φ} {y} (h : Does r s x u y u') (hx : x.Batch) : Flow r s u u' := fun o => by
  obtain ⟨K', -, m⟩ := h (fun _ => none) nofun
  rw [show u.pack _ = packed (u.D, u.p, (fun _ _ _ => default, u.z), fun _ => none) u.o from rfl, play_eq] at m
  obtain ⟨v, hv, e⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨d, so⟩ := tied_support (plays ok r s stores stores Eq x (u.D, u.p, (fun _ _ _ => default, u.z), fun _ => none) u.o u.o hx o rfl fun _ _ _ _ _ _ _ _ => Tied.refl _)
    (P := fun b => Did r s x b.1 u.D (sheet u.p) b.2.1.1 (sheet b.2.1.2.1) ∧ Sound r s b.2.1.1 (sheet b.2.1.2.1)) (fun _ _ q => ⟨q.2.2.1, q.2.2.2.1⟩) hv
  rw [show v.2.1.1 = u'.D from congrArg (·.2.1) e, show v.2.1.2.1 = u'.p from congrArg (·.2.2.1.1) e] at d so
  obtain ⟨c, sh⟩ : ∃ c, Shift r s c (sheet u.p) (sheet u'.p) := by cases x <;> exact ⟨_, d.1⟩
  exact ⟨so, fun c' a q => let ⟨b, q₁, la, k, _⟩ := sh.old c' a q; ⟨b, q₁, la.dg, k⟩⟩
variable (r s bad) in
/-- The calls of the network can give `a`. -/
def Can (p : Calling Φ α) (z : Record Φ) (u : Stand Φ) (a : α) (z' : Record Φ) (u' : Stand Φ) : Prop :=
  ∀ sp K, Plainly K → ∃ K', Plainly K' ∧ (a, (s, z', sp, u'.pack K')) ∈ (lawWith ((wired Φ r).net bad) p (s, z, sp, u.pack K)).support
theorem Can.pure {a : α} : Can r s bad (pure a) z u a z u := fun _ K k => ⟨K, k, mem_lawWith_pure.2 rfl⟩
theorem Can.bind {p : Calling Φ α} {f : α → Calling Φ β} {a b z''} (h : Can r s bad p z u a z' u') (h' : Can r s bad (f a) z' u' b z'' u'') : Can r s bad (p >>= f) z u b z'' u'' := fun sp K k =>
  let ⟨K₁, k₁, m₁⟩ := h sp K k; let ⟨K₂, k₂, m₂⟩ := h' sp K₁ k₁; ⟨K₂, k₂, mem_lawWith_seq.2 ⟨_, m₁, m₂⟩⟩
theorem Can.map {p : Calling Φ α} (f : α → β) {a} (h : Can r s bad p z u a z' u') : Can r s bad (f <$> p) z u (f a) z' u' := h.bind .pure
theorem Can.call {x : Net Φ} {y} (h : ∀ K, Plainly K → ∃ K', Plainly K' ∧ ((y, z'), u'.pack K') ∈ (lawWith (playHand r s) (x.carry s z) (u.pack K)).support) :
    Can r s bad (call (R := Net.Reply) x) z u y z' u' := fun sp K k =>
  let ⟨K', k', m⟩ := h K k; ⟨K', k', by rw [lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩⟩
theorem Does.under {x : Act Φ} {y} (h : Does r s x u y u') {f : x.Reply → α} (K) (k : Plainly K) :
    ∃ K', Plainly K' ∧ (f y, u'.pack K') ∈ (lawWith (playHand r s) (f <$> call (R := Two Act.Reply fun _ => Unit) (.inl x)) (u.pack K)).support :=
  let ⟨K', k', m⟩ := h K k; ⟨K', k', mem_lawWith_map.2 ⟨_, by rw [lawWith_call]; exact m, rfl⟩⟩

variable {cs : List (Moulin.Engine.Common (setup Γ ∅))} {st st' : Party Γ.ρ → Halted (setup Γ ∅)} {v : Party Γ.ρ → List ℕ}
variable (T B) in
/-- Member `j` stands at `y` on the digest `cs`, with the listed entry `v`. -/
structure Put (z : Record Φ) (u : Stand Φ) (j : Party Γ.ρ) (cs : List (Moulin.Engine.Common (setup Γ ∅))) (y : Halted (setup Γ ∅)) (v : List ℕ) : Prop where
  run : ∃ a, u.p.runs[seatOf T j]? = some a ∧ Placed (task T B) a j cs y
  (nonce : u.D.nonces (seatOf T j) = some (nonces (task (C := ∅) T B))) (listed : u.D.listed (seatOf T j) = v)
  (record : z.runs[seatOf T j]? = some (j, task T B, cs)) (noted : z.nonces (seatOf T j) = nonces (task (C := ∅) T B))
  (first : cs = [] → ∀ k, v.getD k 0 = 0) (plain : cs ≠ [] → echoOf y = none ∨ echoOf y = some .final → v = [])
theorem Put.keep {j y w} (h : Put T B z u j cs y w) (h₁ : u'.p.runs[seatOf T j]? = u.p.runs[seatOf T j]?) (h₂ : u'.D.nonces (seatOf T j) = u.D.nonces (seatOf T j))
    (h₃ : u'.D.listed (seatOf T j) = u.D.listed (seatOf T j)) (h₄ : z'.runs[seatOf T j]? = z.runs[seatOf T j]?) (h₅ : z'.nonces (seatOf T j) = z.nonces (seatOf T j)) : Put T B z' u' j cs y w :=
  ⟨h₁ ▸ h.run, h₂.trans h.nonce, h₃.trans h.listed, h₄.trans h.record, h₅.trans h.noted, h.first, h.plain⟩
variable (T B) in
structure Lined (z : Record Φ) (u : Stand Φ) (cs : List (Moulin.Engine.Common (setup Γ ∅))) (st : Party Γ.ρ → Halted (setup Γ ∅)) (v : Party Γ.ρ → List ℕ) : Prop where
  (even : Even u.z) (passed : u.p.passed = []) (zero : ∀ i ∈ T, ∀ k, (cs.getLast?.elim [] (·.aux i)).getD k 0 = 0) (put : ∀ j ∈ T, Put T B z u j cs (st j) (v j))
variable (T B) in
def Sent' (y : Party Γ.ρ → Option (Message Φ)) (cs : List (Moulin.Engine.Common (setup Γ ∅))) (st : Party Γ.ρ → Halted (setup Γ ∅)) (v : Party Γ.ρ → List ℕ) : Prop :=
  ∀ j ∈ T, y j = some (sending Φ (task T B, cs) j (st j) (v j))
abbrev Going (Φ : Suite (setup Γ ∅)) := Record Φ × Stand Φ × (Party Γ.ρ → Option (Message Φ))
variable (T B r s cs) in
/-- Member `j` gets the reply `x`, and the record moves by `note`. -/
def Turn (x : Moulin.Engine.Common (setup Γ ∅)) (held : Party Γ.ρ → Fin 192 → Moulin.Engine.Cell → Moulin.Fp) (tags : Party Γ.ρ → Party Γ.ρ → Φ.Tag) (note : Party Γ.ρ → Message Φ → Record Φ → Record Φ)
    (j : Party Γ.ρ) (g g' : Going Φ) : Prop := ∃ m, Does r s (.reply (seatOf T j) x (held j) (tags j)) g.2.1 (some m) g'.2.1 ∧ g.1.runs[seatOf T j]? = some (j, task T B, cs) ∧
      g'.1 = note j m g.1 ∧ g'.2.2 = update g.2.2 j (some m)
theorem Lined.round (ok : Γ.OnLines) (hS : #T ≤ 256) (h : Lined T B z u cs st v) {x held tags note} (h1 : cs = [] → x.nonces = nonces (task (C := ∅) T B)) (h2 : x.handle = 0) (h3 : ∀ j ∈ T, x.aux j = v j)
    (hn : ∀ j m (z : Record Φ), (note j m z).runs = (z.took (seatOf T j) x).runs ∧ (note j m z).nonces = z.nonces)
    (hop : ∀ j ∈ T, ∃ m k, st j = .inr (m, k) ∧ Calm m ∧ (∀ e ∈ m.echo, ∀ i ∈ T.erase j, tags j i = (flatStream Φ (.inl (e, i, j, between i j (task T B, cs), x.aux i))).1) ∧
      Hop₁ (k ⟨x.body, held j, 0, (0, 0, 1, 0), 0, none⟩) (st' j) ∧ OnEngine.Alive (st' j)) {l : List (Party Γ.ρ)} (nd : l.Nodup) (all : ∀ i, i ∈ l ↔ i ∈ T) (y) :
    ∃ g v', Joined.InTurn (Turn r s T B cs x held tags note) l (z, u, y) g ∧ Lined T B g.1 g.2.1 (x :: cs) st' v' ∧ Sent' T B g.2.2 (x :: cs) st' v' ∧ Flow r s u g.2.1 ∧ g.2.1.o = u.o := by
  have zero : ∀ i ∈ T, ∀ k, ((x :: cs).getLast?.elim [] (·.aux i)).getD k 0 = 0 := fun i hi k => by
    rcases cs with _ | ⟨c₀, cs⟩
    · simpa [h3 i hi] using (h.put i hi).first rfl k
    · simpa [List.getLast?_cons_cons] using h.zero i hi k
  suffices ∀ (l : List (Party Γ.ρ)) z u (y : Party Γ.ρ → Option (Message Φ)) (v' : Party Γ.ρ → List ℕ), l.Nodup → (∀ i ∈ l, i ∈ T) → Even u.z → u.p.passed = [] →
      (∀ j ∈ T, if j ∈ l then Put T B z u j cs (st j) (v j) else Put T B z u j (x :: cs) (st' j) (v' j) ∧ y j = some (sending Φ (task T B, x :: cs) j (st' j) (v' j))) →
      ∃ g v', Joined.InTurn (Turn r s T B cs x held tags note) l (z, u, y) g ∧ Lined T B g.1 g.2.1 (x :: cs) st' v' ∧ Sent' T B g.2.2 (x :: cs) st' v' ∧ Flow r s u g.2.1 ∧ g.2.1.o = u.o from
    this l z u y v nd (fun i => (all i).1) h.even h.passed fun j hj => by simpa only [if_pos ((all j).2 hj)] using h.put j hj
  intro l
  induction l with
  | nil => exact fun z u y v' _ _ ev ps p => ⟨_, v', rfl, ⟨ev, ps, zero, fun j hj => (p j hj).1⟩, fun j hj => (p j hj).2, .refl, rfl⟩
  | cons i l ih =>
    intro z u y v' nd sub ev ps p
    have hi := sub i (.head _)
    have pi := p i hi
    rw [if_pos (.head _)] at pi
    obtain ⟨a, ha, pa⟩ := pi.run
    obtain ⟨m, k, e₁, cm, tg, hp, al⟩ := hop i hi
    obtain ⟨b, own, w, z₁, pb, hw, ev', g⟩ := go_reply (r := r) (s := s) (o := u.o) (D := u.D) (tags := tags i) rfl ev hS ha (e₁ ▸ pa) cm hi pi.nonce h1 h2 ((h3 i hi).trans pi.listed.symm) tg h.zero hp al
    let u₁ : Stand Φ := ⟨{ u.D with listed := update u.D.listed (seatOf T i) w }, ⟨u.p.runs.set (seatOf T i) b, u.p.passed, own⟩, u.o, z₁⟩
    have does : Does r s (.reply (seatOf T i) x (held i) (tags i)) u (some (sending Φ (task T B, x :: cs) i (st' i) w)) u₁ := does_of (g.bind (.pure _))
    obtain ⟨g', v'', f, k₁, k₂, k₃, k₄⟩ := ih (note i _ z) u₁ (update y i (some (sending Φ (task T B, x :: cs) i (st' i) w))) (update v' i w) (List.nodup_cons.1 nd).2 (fun j hj => sub j (.tail _ hj)) ev' ps fun j hj => by
      by_cases n : j = i
      · subst n
        rw [if_neg (List.nodup_cons.1 nd).1, update_self, update_self]
        refine ⟨⟨⟨b, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, pb⟩, pi.nonce, update_self .., ?_, by rw [(hn ..).2]; exact pi.noted, nofun, fun _ => hw⟩, rfl⟩
        rw [(hn ..).1, Record.took, List.getElem?_modify_eq, pi.record]
        refine congrArg (fun x => some (j, task T B, x :: cs)) ?_
        rw [pi.noted, show (if cs = [] then nonces (task (C := ∅) T B) else x.nonces) = x.nonces by split; exacts [(h1 ‹_›).symm, rfl], ← h2]
      · have ne : seatOf T i ≠ seatOf T j := fun e => n (seatOf_inj hi e).symm
        have q := p j hj
        simp only [List.mem_cons, n, false_or] at q
        rw [update_of_ne n, update_of_ne n]
        have far {cs' y w'} (q : Put T B z u j cs' y w') : Put T B (note i (sending Φ (task T B, x :: cs) i (st' i) w) z) u₁ j cs' y w' :=
          q.keep (List.getElem?_set_ne ne) rfl (update_of_ne ne.symm ..) (by rw [(hn ..).1, Record.took, List.getElem?_modify_ne _ _ ne]) (by rw [(hn ..).2])
        split <;> simp only [*, if_true, if_false] at q
        exacts [far q, ⟨far q.1, q.2⟩]
    exact ⟨g', v'', ⟨(_, u₁, _), ⟨_, does, pi.record, rfl, rfl⟩, f⟩, k₁, k₂, (does.flow ok trivial).trans k₃, k₄⟩
/-- The record keeps its tasks, its seats and the runs that wait at List. -/
def Holds (z z' : Record Φ) : Prop := z'.task = z.task ∧ z'.seat = z.seat ∧ z.ready ⊆ z'.ready
variable (T B cs) in
def noting (x : Moulin.Engine.Common (setup Γ ∅)) (j : Party Γ.ρ) (_ : Message Φ) (z : Record Φ) : Record Φ :=
  { z.took (seatOf T j) x with ready := if past (task (C := ∅) T B, cs) = -1 then insert (seatOf T j) z.ready else z.ready }
theorem roll_turns {x held tags} (out : past (task (C := ∅) T B, cs) ∉ Set.Icc 0 2) : ∀ (l : List (Party Γ.ρ)) (g g' : Going Φ), Joined.InTurn (Turn r s T B cs x held tags (noting T B cs x)) l g g' →
    Can r s bad (l.foldlM (fun y j => update y j <$> Option.join <$> call (R := Net.Reply) (.act (.reply (seatOf T j) x (held j) (tags j)))) g.2.2) g.1 g.2.1 g'.2.2 g'.1 g'.2.1 ∧ Holds g.1 g'.1 ∧
      (past (task (C := ∅) T B, cs) = -1 → ∀ j ∈ l, seatOf T j ∈ g'.1.ready)
  | [], g, _, h => by cases h; exact ⟨.pure, ⟨rfl, rfl, Subset.rfl⟩, fun _ => nofun⟩
  | i :: l, g, g', ⟨g₁, ⟨m, does, rec, e₁, e₂⟩, h⟩ => by
    obtain ⟨c, k, rd⟩ := roll_turns out l g₁ g' h
    refine ⟨.bind (a := g₁.2.2) (e₂ ▸ .map _ (.map Option.join (a := some (some m)) (.call fun K q => ?_))) c, ⟨k.1.trans (e₁ ▸ rfl), k.2.1.trans (e₁ ▸ rfl), Subset.trans ?_ k.2.2⟩, fun p j hj => ?_⟩
    · simp only [Net.carry, rec, Option.elim_some, if_neg out, e₁]
      exact does.under K q
    · rw [e₁, noting]; dsimp only; split; exacts [subset_insert .., Subset.rfl]
    · obtain rfl | hj := List.mem_cons.1 hj
      · refine k.2.2 ?_
        rw [e₁, noting]; dsimp only; rw [if_pos p]; exact mem_insert_self ..
      · exact rd p j hj
theorem Sent'.tags {y} (h : Sent' (Φ := Φ) T B y cs st v) {i j e} (hj : j ∈ T) (hi : i ∈ T.erase j) (he : echoOf (st i) = some e) :
    tagsFor (task T B) y j i = (flatStream Φ (.inl (e, i, j, between i j (task T B, cs), v i))).1 := by
  simp only [tagsFor, h i (mem_of_mem_erase hi), Option.elim_some, sending, he]
  exact entryFor_map (mem_erase.2 ⟨(ne_of_mem_erase hi).symm, mem_union_left _ hj⟩) _ _
/-- **Rounds of the relay** along the paths of the members. -/
theorem relay_path (ok : Γ.OnLines) (hS : #T ≤ 256) {fin : Party Γ.ρ → Halted (setup Γ ∅)} (al : ∀ j ∈ T, OnEngine.Alive (fin j)) : ∀ (ms : List (Party Γ.ρ → Sent (setup Γ ∅))) (ns : List ℕ) cs st v (z : Record Φ) u y,
    ns.length = ms.length → Lined T B z u cs st v → Sent' T B y cs st v → (∀ j ∈ T, Trace (resume (st j)) (ms.map fun m => (m j, hub T B m j)) (fin j)) →
    (∀ m ∈ ms, ∃ e, ∀ j ∈ T, Calm (m j) ∧ (m j).echo = e) → (2 < past (task (C := ∅) T B, cs) ∨ past (task (C := ∅) T B, cs) + ms.length ≤ 0) → ∃ y' z' u' cs' v',
      Can r s bad (ns.foldlM (fun y _ => roll T fun j => Option.join <$> call (R := Net.Reply) (.act (.reply (seatOf T j) (answerTo (task T B) y (layout (task T B)))
        (MoulinUnaided.Engine.Witness.held (task T B) (layout (task T B)) (MoulinUnaided.EngineWire.Witness.bodies y) j) (tagsFor (task T B) y j)))) y) z u y' z' u' ∧
      Lined T B z' u' (cs' ++ cs) fin v' ∧ Sent' T B y' (cs' ++ cs) fin v' ∧ cs'.length = ms.length ∧ Holds z z' ∧ Flow r s u u' ∧ u'.o = u.o ∧
      (ms ≠ [] → past (task (C := ∅) T B, cs) + ms.length = 0 → ∀ j ∈ T, seatOf T j ∈ z'.ready)
  | [], [], cs, st, v, z, u, y, _, lk, sent, tr, _, _ => ⟨y, z, u, [], v, .pure, ⟨lk.even, lk.passed, lk.zero, fun j hj => resume_nil (tr j hj) ▸ lk.put j hj⟩,
      fun j hj => resume_nil (tr j hj) ▸ sent j hj, rfl, ⟨rfl, rfl, Subset.rfl⟩, .refl, rfl, nofun⟩
  | m :: ms, _ :: ns, cs, st, v, z, u, y, len, lk, sent, tr, calm, out => by
    obtain ⟨e, ce⟩ := calm m (.head _)
    have : ∀ j, ∃ w, j ∈ T → (∃ k, st j = .inr (m j, k) ∧ Hop₁ (k (hub T B m j)) w) ∧ Trace (resume w) (ms.map fun m => (m j, hub T B m j)) (fin j) := fun j => by
      by_cases hj : j ∈ T
      swap; · exact ⟨.inl none, fun h => absurd h hj⟩
      obtain ⟨k, e, t⟩ := resume_cons (tr j hj)
      obtain ⟨w, a, b⟩ := t.resume
      exact ⟨w, fun _ => ⟨⟨k, e, a⟩, b⟩⟩
    choose st' hs using this
    have same := relay_congr (B := B) (m := MoulinUnaided.EngineWire.Witness.bodies (Γ := Φ) y) (m' := (m · |>.body)) (fun j hj => by
      obtain ⟨⟨k, q, -⟩, -⟩ := hs j hj; rw [MoulinUnaided.EngineWire.Witness.bodies, sent j hj, q]; rfl) (layout (task T B))
    have aux (j) (hj : j ∈ T) : (answerTo (task T B) y (layout (task T B))).aux j = v j := by simp only [answerTo, sent j hj]; rfl
    obtain ⟨g, v₁, turns, lk', sent', fl, eo⟩ := lk.round (r := r) (s := s) (st' := st') (x := answerTo (task T B) y (layout (task T B)))
      (held := MoulinUnaided.Engine.Witness.held (task T B) (layout (task T B)) (MoulinUnaided.EngineWire.Witness.bodies y)) (tags := tagsFor (task T B) y) (note := noting T B cs _) ok hS
      (fun _ => rfl) rfl aux (fun _ _ _ => ⟨rfl, rfl⟩) (fun j hj => by
        obtain ⟨⟨k, q, hop⟩, t⟩ := hs j hj
        refine ⟨_, k, q, (ce j hj).1, fun e' he i hi => ?_, by rw [answerTo, same.1, same.2]; exact hop, ?_⟩
        · have hi' := mem_of_mem_erase hi
          obtain ⟨⟨_, q', -⟩, -⟩ := hs i hi'
          rw [aux i hi']
          exact sent.tags hj hi (by rw [q']; exact (ce i hi').2.trans ((ce j hj).2.symm.trans he))
        rcases ms with _ | ⟨m', ms⟩
        · exact resume_nil t ▸ al j hj
        · obtain ⟨_, q, -⟩ := resume_cons t
          obtain ⟨_, c⟩ := calm m' (.tail _ (.head _))
          rw [q]; exact ⟨nofun, fun _ u => by cases u; exact (c j hj).1⟩) (sort_nodup T (· ≤ ·)) (fun _ => mem_sort _) fun _ => none
    simp only [List.length_cons] at out len
    obtain ⟨c₁, k₁, rd⟩ := roll_turns (bad := bad) (by simp only [Set.mem_Icc]; omega) _ _ _ turns
    have nx : past (task (C := ∅) T B, answerTo (task T B) y (layout (task T B)) :: cs) = past (task (C := ∅) T B, cs) + 1 := past_cons (d := (task T B, cs))
    obtain ⟨y', z', u', cs', v', c, lk'', sent'', l, k, f, eo', rd'⟩ := relay_path ok hS al ms ns _ st' v₁ g.1 g.2.1 g.2.2 (by omega) lk' sent' (fun j hj => (hs j hj).2)
      (fun m h => calm m (.tail _ h)) (by rw [nx]; omega)
    refine ⟨y', z', u', cs' ++ [answerTo (task T B) y (layout (task T B))], v', .bind c₁ c, by simpa using lk'', by simpa using sent'', by simp [l],
      ⟨k.1.trans k₁.1, k.2.1.trans k₁.2.1, k₁.2.2.trans k.2.2⟩, fl.trans f, eo'.trans eo, fun _ p j hj => ?_⟩
    simp only [List.length_cons] at p
    by_cases n : ms = []
    · subst n; exact k.2.2 (rd (by simp at p; omega) j ((mem_sort _).2 hj))
    · exact rd' n (by rw [nx]; omega) j hj

end Glaze.Game.Joined.OnEngine.Wire.Honest
