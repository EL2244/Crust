import MoulinHelped.Proof.KeyConsistency.AboveJoin
import MoulinHelped.Proof.KeyConsistency.AbovePassEnter
import MoulinHelped.Proof.KeyConsistency.AbovePassList
import MoulinHelped.Proof.Packed.UpAfter
open Common.Hop Moulin MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def passLaw (aim : Aim G) (g : Oracles) (z : Upst G) (a : PrepRun G) (κ : PrepResult G) : PMF (Response G × Upst G) :=
  ((World.commit z.1 (mode' Task.plan (later G g) true aim G.maxRuns) a κ).run z.2).map
    fun r : (Response G × World G) × (State G × Bool) => (r.1.1, r.1.2, r.2)

theorem pmf_bind_eq {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem avg_pure' {α : Type} (x : α) (φ : α → ℝ≥0∞) : avg (pure x : PMF α) φ = φ x := avg_pure x φ

theorem plant_split (z : Upst G) (n : ℕ → Omega) :
    z.plant n = ({ z.1 with committed := addAt (z.shift n) 0 z.1.committed }, z.2.1.bump (z.shift n), z.2.2) := rfl
theorem shift_below (z : Upst G) {n n' : ℕ → Omega} (h : ∀ k < z.makes, n k = n' k) : z.shift n = z.shift n' := by
  funext no j
  rcases e : z.1.committed[no]? with _ | ⟨I, v⟩
  · simp only [Upst.shift, e]
  · rcases hI : I.1 with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · simp only [Upst.shift, e, hI]; rw [h _ (keyNo_lt_makes e (by rw [hI]))]
    · simp only [Upst.shift, e, hI]
    · simp only [Upst.shift, e, hI]
theorem shift_of_tags {z z' : Upst G} (h1 : z.1 = z'.1) (h2 : ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares), z.1.committed[no]? = some (I, v) →
    I.1 matches .keygen _ → z.2.1.firstTag I = z'.2.1.firstTag I) (n : ℕ → Omega) : z.shift n = z'.shift n := by
  funext no j
  rcases e : z.1.committed[no]? with _ | ⟨I, v⟩
  · have e' : z'.1.committed[no]? = none := h1 ▸ e
    simp only [Upst.shift, e, e']
  · have e' : z'.1.committed[no]? = some (I, v) := h1 ▸ e
    have k : z.keyNo no = z'.keyNo no := by simp only [Upst.keyNo, h1]
    rcases hI : I.1 with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · have p : z.Pending no ↔ z'.Pending no := by
        simp only [Upst.Pending, e, e', Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro hp I' v' ⟨rfl, rfl⟩; rw [← h2 no I v e (by rw [hI])]; exact hp I v ⟨rfl, rfl⟩
        · rintro hp I' v' ⟨rfl, rfl⟩; rw [h2 no I v e (by rw [hI])]; exact hp I v ⟨rfl, rfl⟩
      simp only [Upst.shift, e, e', hI, k, p]
    · simp only [Upst.shift, e, e', hI]
    · simp only [Upst.shift, e, e', hI]

theorem shift_om_only (z : Upst G) (n : ℕ → Omega) : OmOnly (z.shift n) := by
  intro no j x hx
  rcases e : z.1.committed[no]? with _ | ⟨I, v⟩
  · simp [Upst.shift, e]
  · rcases hI : I.1 with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · simp only [Upst.shift, e, hI]; split_ifs <;> simp [hx]
    · simp [Upst.shift, e, hI]
    · simp [Upst.shift, e, hI]
theorem enter_bump_fields {δ : ℕ → Party G → OutputShares} (hδ : OmOnly δ) (seat : Party G) (dg : Transcript G) (no of : ℕ)
    (told : ℕ → Option (ℕ → Fp)) (out : OutputShares) (s : State G) (hz : ∀ S key ρ, dg.task = .reshare S key ρ → δ no seat = 0) :
    State.enter realHooks ⟨seat, dg, no, of, told, out + δ no seat⟩ (s.bump δ) =
      (fun r => (r.1, r.2.bump δ)) <$> State.enter realHooks ⟨seat, dg, no, of, told, out⟩ s :=
  enter_bump hδ ⟨seat, dg, no, of, told, out⟩ s hz
theorem rid_fst {d : Transcript G} {I : SessionId G} (h : d.sid = some I) : I.1 = d.task := by
  unfold Transcript.sid at h
  cases e : d.past.getLast? <;> simp [e] at h
  rw [← h]
theorem lookup_getElem_idxOf {l : List (SessionId G × (Party G → OutputShares))} {I : SessionId G} {v : Party G → OutputShares} (h : l.lookup I = some v) :
    l[(l.map Prod.fst).idxOf I]? = some (I, v) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases e : I = x.1
    · subst e; simp [List.lookup] at h; simp only [List.map_cons, List.idxOf_cons_self, List.getElem?_cons_zero]; exact congrArg some (Prod.ext rfl h)
    · have : (I == x.1) = false := beq_false_of_ne e
      have h2 : (x.1 == I) = false := beq_false_of_ne (Ne.symm e)
      simp only [List.lookup, this] at h
      simp [List.idxOf_cons, h2, ih h]

theorem firstTag_of_push {s s' : State G} {τ : Tag G} {I : SessionId G} (h : s'.tags = τ :: s.tags) (hr : τ.2.1.sid ≠ some I) :
    s'.firstTag I = s.firstTag I := by
  simp [State.firstTag, h, List.find?_append, hr]
theorem firstTag_of_same {s s' : State G} (h : s'.tags = s.tags) (I : SessionId G) : s'.firstTag I = s.firstTag I := by
  simp [State.firstTag, h]

theorem run_enter_map (g : Oracles) (aim : Aim G) (E : Entry G) (w : World G) (s : State G × Bool) :
    StateT.run ((fun x => (x, w)) <$> (mode' Task.plan (later G g) true aim G.maxRuns).enter E) s =
      PMF.map (fun p => ((p.1, w), p.2)) (PMF.map (fun r => (r.1, r.2, s.2)) (fixed g (State.enter realHooks E s.1))) := rfl
theorem run_pure_pass (g : Oracles) (x : Response G × World G) (s : State G × Bool) :
    StateT.run (pure x : Laws (later G g) (Response G × World G)) s = PMF.pure (x, s) := rfl

theorem avg_congr_support {β : Type} {p : PMF β} {f f' : β → ℝ≥0∞} (e : ∀ b ∈ p.support, f b = f' b) : avg p f = avg p f' :=
  le_antisymm (avg_le_avg fun b h => (e b h).le) (avg_le_avg fun b h => (e b h).ge)
theorem ideal0_om (w : World G) (a : PrepRun G) (κ : PrepResult G) : ∀ v ∈ (w.ideal0 a κ).support, v .seedCoin = 0 := by
  intro v hv
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  simp
def idealF (r : Row) (s : Pair) (qm : Proof.Quotient) (ω : Omega) (u : Fin 1301 → Twin)
    (x : (Fin 2968 → Twin) × (Fin 112 → Twin)) : OutputShares := let b := bits r s
  fun | .key => cut (2944, 0) (keyAndGram r s) | .quotient => ofP (nth fun c => ((qm c).val : Fp)) | .seedCoin => ofP (nth ω)
      | .testBits => ofP (nth ![b.1.toNat, b.2.toNat]) | .tieMask => cut (21, 1301) (nth u)
      | .macKeys => cut (2968, 1328) (nth x.1) | .tagTest => cut (56, 112) (nth x.2) | _ => 0
theorem ideal_avg_make (w : World G) (a : PrepRun G) (κ : PrepResult G) (ρ : ℕ) (ht : a.transcript.task = .keygen ρ) (φ : OutputShares → ℝ≥0∞) :
    avg (w.ideal a κ) φ = avg (w.ideal0 a κ) fun v0 => avg (unif Omega) fun ω => φ (update v0 .seedCoin (ofP (nth ω))) := by
  rw [World.ideal0, Key.avg_map]
  simp only [update_idem]
  simp only [World.idealOn, ht, pmf_bind_eq, Key.avg_bind', avg_pure']
  refine congrArg _ (funext fun s => congrArg _ (funext fun qm => ?_))
  have e : ∀ (ω₀ ω : Omega) (u : Fin 1301 → Twin) (x : (Fin 2968 → Twin) × (Fin 112 → Twin)),
      update (idealF (Task.keygen (G := G) ρ).row s qm ω₀ u x) .seedCoin (ofP (nth ω)) = idealF (Task.keygen (G := G) ρ).row s qm ω u x := by
    intro ω₀ ω u x; funext y; cases y <;> simp [idealF]
  show (avg (unif Omega) fun ω => avg (unif (Fin 1301 → Twin)) fun u => avg (unif ((Fin 2968 → Twin) × (Fin 112 → Twin))) fun x =>
      φ (idealF (Task.keygen (G := G) ρ).row s qm ω u x)) =
    avg (unif Omega) fun ω₀ => avg (unif (Fin 1301 → Twin)) fun u => avg (unif ((Fin 2968 → Twin) × (Fin 112 → Twin))) fun x =>
      avg (unif Omega) fun ω => φ (update (idealF (Task.keygen (G := G) ρ).row s qm ω₀ u x) .seedCoin (ofP (nth ω)))
  simp only [e, Key.avg_const]
  rw [Key.avg_comm]
  refine congrArg _ (funext fun u => ?_)
  exact Key.avg_comm _ _ _
theorem ideal_om_zero (w : World G) (a : PrepRun G) (κ : PrepResult G) (ht : ∀ ρ, a.transcript.task ≠ .keygen ρ) :
    ∀ v ∈ (w.ideal a κ).support, v .seedCoin = 0 := by
  intro v hv
  unfold World.ideal World.idealOn at hv
  rcases e : a.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · exact absurd e (ht ρ)
  · rw [e] at hv
    dsimp only at hv
    rcases hm : ((Task.batch S key K : Task G).holders \ G.corrupt).min with _ | h <;> simp only [hm] at hv
    · rw [(PMF.mem_support_pure_iff _ _).1 hv]; rfl
    · simp only [pmf_bind_eq, PMF.mem_support_bind_iff] at hv
      obtain ⟨_, -, _, -, _, -, _, -, hv'⟩ := hv
      rw [(PMF.mem_support_pure_iff _ _).1 hv']
  · rw [e] at hv
    simp only [World.handed, PMF.mem_support_map_iff] at hv
    obtain ⟨_, -, rfl⟩ := hv
    rfl
theorem ideal_avg_other (w : World G) (a : PrepRun G) (κ : PrepResult G) (ht : ∀ ρ, a.transcript.task ≠ .keygen ρ) (φ : OutputShares → ℝ≥0∞) :
    avg (w.ideal a κ) φ = avg (w.ideal0 a κ) φ := by
  rw [World.ideal0, Key.avg_map]
  refine avg_congr_support fun v hv => ?_
  rw [← ideal_om_zero w a κ ht v hv, update_eq_self]
theorem added_om (w : World G) (a : PrepRun G) (κ : PrepResult G) (ρ : ℕ) (ht : a.transcript.task = .keygen ρ) (v0 : OutputShares) (X : Vals)
    (π : Table G) (j : Party G) :
    w.added a κ (update v0 .seedCoin X) π j = w.added a κ v0 π j + Pi.single .seedCoin (vanishing ρ j • (X - v0 .seedCoin)) := by
  funext x
  by_cases hx : x = .seedCoin
  · subst hx; simp [World.added, shiftTo, ht, Task.committee, smul_sub]
  · simp [World.added, shiftTo, ht, Task.committee, hx]

theorem append_new {L : List (SessionId G × (Party G → OutputShares))} {I : SessionId G} (hL : L.lookup I = none) (x : Party G → OutputShares) :
    (List.map (fun y => y.1) (L ++ [(I, x)])).idxOf I = L.length ∧ (L ++ [(I, x)]).lookup I = some x ∧
      List.take L.length (L ++ [(I, x)]) = L := by
  induction L with
  | nil => simp
  | cons y L ih =>
    have hy : y.1 ≠ I := by
      intro e; subst e; simp [List.lookup] at hL
    have b1 : (I == y.1) = false := beq_false_of_ne (Ne.symm hy)
    have b2 : (y.1 == I) = false := beq_false_of_ne hy
    have hL' : L.lookup I = none := by simpa [List.lookup, b1] using hL
    obtain ⟨h1, h2, h3⟩ := ih hL'
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.cons_append, List.map_cons, List.idxOf_cons, b2, Bool.false_eq_true, ↓reduceIte, h1, List.length_cons]
    · simp only [List.cons_append, List.lookup, b1, h2]
    · simp only [List.cons_append, List.length_cons, List.take_succ_cons, h3]
theorem addAt_countP {α β : Type} [AddCommMonoid β] (q : α × β → Bool) (hq : ∀ x y : α × β, x.1 = y.1 → q x = q y)
    (h : ℕ → β) (k : ℕ) (l : List (α × β)) : (addAt h k l).countP q = l.countP q := by
  have := addAt_take_countP' q hq h k l.length l
  rwa [List.take_length, List.take_of_length_le (by simp [addAt])] at this
theorem addAt_congr {α β : Type} [AddCommMonoid β] {h h' : ℕ → β} (k : ℕ) (l : List (α × β))
    (e : ∀ i < l.length, h (k + i) = h' (k + i)) : addAt h k l = addAt h' k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    rw [addAt_cons, addAt_cons, ih (k + 1) fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1] using e (i + 1) (by simpa using hi),
      show h k = h' k by simpa using e 0 (by simp)]

theorem shift_new (z : Upst G) {I : SessionId G} {ρ : ℕ} (hI1 : I.1 = .keygen ρ) (x0 : Party G → OutputShares)
    (htg : z.2.1.firstTag I = none) (n : ℕ → Omega) (ω : Omega) (j : Party G) :
    Upst.shift ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), z.2.1, z.2.2) (update n z.makes ω)
      z.1.committed.length j = Pi.single .seedCoin (vanishing ρ j • ofP (nth ω)) := by
  have e : (z.1.committed ++ [(I, x0)])[z.1.committed.length]? = some (I, x0) := by simp
  have k : (z.1.committed.take z.1.committed.length).countP (fun y => y.1.1 matches .keygen _) = z.makes := by
    rw [List.take_length, Upst.makes, List.countP_map]; rfl
  simp only [Upst.shift, e, hI1, Upst.Pending, Upst.keyNo, List.take_append_of_le_length le_rfl]
  rw [if_pos (fun I' v' h' => by simp only [Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.1]; exact htg)]
  congr 4
  convert update_self z.makes ω n using 2
theorem shift_old (z : Upst G) (I : SessionId G) (x0 : Party G → OutputShares) (n : ℕ → Omega) (ω : Omega) (no : ℕ)
    (hno : no < z.1.committed.length) :
    Upst.shift ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), z.2.1, z.2.2) (update n z.makes ω) no =
      z.shift n no := by
  have e : (z.1.committed ++ [(I, x0)])[no]? = z.1.committed[no]? := List.getElem?_append_left hno
  have k : ((z.1.committed ++ [(I, x0)]).take no) = z.1.committed.take no := List.take_append_of_le_length hno.le
  funext j
  rcases e' : z.1.committed[no]? with _ | ⟨I', v'⟩
  · simp only [Upst.shift, e, e']
  · rcases hI : I'.1 with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · have hm : z.keyNo no < z.makes := keyNo_lt_makes e' (by rw [hI])
      simp only [Upst.shift, e, e', hI, Upst.Pending, Upst.keyNo, k]
      rw [update_of_ne (show List.countP _ (List.take no z.1.committed) ≠ z.makes from Nat.ne_of_lt hm)]
    · simp only [Upst.shift, e, e', hI]
    · simp only [Upst.shift, e, e', hI]

theorem first_core_make (g : Oracles) (z : Upst G) (n : ℕ → Omega) (hz : ∀ b ∈ z.2.1.runs, b.own.1 < z.1.committed.length)
    (a : PrepRun G) (κ : PrepResult G) {I : SessionId G} {ρ : ℕ} (hI1 : I.1 = .keygen ρ) (htg : z.2.1.firstTag I = none)
    (ht : a.transcript.task = .keygen ρ) (v0 : OutputShares) (om0 : v0 .seedCoin = 0) (π : Table G) (ω : Omega) (X : OutputShares) (C : ℕ)
    (F : Response G × Upst G → ℝ≥0∞) :
    avg (fixed g (State.enter realHooks ⟨a.party, a.transcript, z.1.committed.length, C, κ.revealed,
        X + z.1.added a κ (update v0 .seedCoin (ofP (nth ω))) π a.party⟩ (State.bump (z.shift n) z.2.1)))
      (fun r => F (r.1, ⟨z.1.runs, z.1.tags, z.1.tables,
        addAt (z.shift n) 0 z.1.committed ++ [(I, z.1.added a κ (update v0 .seedCoin (ofP (nth ω))) π)]⟩, r.2, z.2.2)) =
    avg (fixed g (State.enter realHooks ⟨a.party, a.transcript, z.1.committed.length, C, κ.revealed, X + z.1.added a κ v0 π a.party⟩ z.2.1))
      (fun r => F (r.1, Upst.plant (⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, z.1.added a κ v0 π)]⟩, r.2, z.2.2)
        (update n z.makes ω))) := by
  set x0 := z.1.added a κ v0 π with hx0
  set δ := Upst.shift ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), z.2.1, z.2.2)
    (update n z.makes ω) with hδ
  have hnew : ∀ j, δ z.1.committed.length j = Pi.single .seedCoin (vanishing ρ j • ofP (nth ω)) := fun j => shift_new z hI1 x0 htg n ω j
  have hold : ∀ no < z.1.committed.length, δ no = z.shift n no := fun no h => shift_old z I x0 n ω no h
  have hb : State.bump (z.shift n) z.2.1 = State.bump δ z.2.1 := by
    simp only [State.bump]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    rw [hold r.own.1 (hz r hr)]
  have hx : z.1.added a κ (update v0 .seedCoin (ofP (nth ω))) π = x0 + δ z.1.committed.length := by
    funext j; rw [added_om z.1 a κ ρ ht, om0, sub_zero, Pi.add_apply, hnew]
  rw [hb, hx, Pi.add_apply, ← add_assoc, enter_bump_fields (shift_om_only _ _) a.party a.transcript z.1.committed.length C κ.revealed
    (X + x0 a.party) z.2.1 (fun S key ρ' h => by rw [ht] at h; cases h), fixed_map, Key.avg_map]
  refine avg_congr_support fun r hr => ?_
  have tg := leaves_fixed' g (enter_leaves _ z.2.1) r hr
  have sh : Upst.shift ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), r.2, z.2.2)
      (update n z.makes ω) = δ := by
    refine shift_of_tags (z := ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), r.2, z.2.2))
      (z' := ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), z.2.1, z.2.2)) rfl
      (fun no I' v' e hm => ?_) _
    rcases tg with t | ⟨hb', -⟩
    · exact firstTag_of_same t I'
    · simp [ht] at hb'
  simp only [plant_split, sh, addAt_append, zero_add]
  rw [addAt_congr (h := δ) (h' := z.shift n) 0 z.1.committed (fun i hi => by rw [zero_add]; exact hold i hi)]

theorem makes_other (z : Upst G) {I : SessionId G} (hI1 : ∀ ρ, I.1 ≠ .keygen ρ) (x0 : Party G → OutputShares) (s : State G) (b : Bool) :
    Upst.makes ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), s, b) = z.makes := by
  simp only [Upst.makes, List.map_append, List.countP_append, List.map_cons, List.map_nil, List.countP_cons,
    List.countP_nil]
  rcases hc : I.1 with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · exact absurd hc (hI1 ρ)
  all_goals simp
theorem first_core_other (g : Oracles) (z : Upst G) (n : ℕ → Omega) (hz : ∀ b ∈ z.2.1.runs, b.own.1 < z.1.committed.length)
    (a : PrepRun G) (κ : PrepResult G) {I : SessionId G} (hI1 : ∀ ρ, I.1 ≠ .keygen ρ) (x0 : Party G → OutputShares)
    (X : OutputShares) (C : ℕ) (F : Response G × Upst G → ℝ≥0∞) :
    avg (fixed g (State.enter realHooks ⟨a.party, a.transcript.afterCommit, z.1.committed.length, C, κ.revealed, X + x0 a.party⟩ (State.bump (z.shift n) z.2.1)))
      (fun r => F (r.1, ⟨z.1.runs, z.1.tags, z.1.tables, addAt (z.shift n) 0 z.1.committed ++ [(I, x0)]⟩, r.2, z.2.2)) =
    avg (fixed g (State.enter realHooks ⟨a.party, a.transcript.afterCommit, z.1.committed.length, C, κ.revealed, X + x0 a.party⟩ z.2.1))
      (fun r => avg (unif Omega) fun ω => F (r.1, Upst.plant (⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩,
        r.2, z.2.2) (update n z.makes ω))) := by
  set δ := Upst.shift ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), z.2.1, z.2.2)
    (update n z.makes (n z.makes)) with hδ
  have hold : ∀ no < z.1.committed.length, δ no = z.shift n no := fun no h => shift_old z I x0 n (n z.makes) no h
  have hnew : δ z.1.committed.length = 0 := by
    funext j
    have e : (z.1.committed ++ [(I, x0)])[z.1.committed.length]? = some (I, x0) := by simp
    rcases hc : I.1 with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · exact absurd hc (hI1 ρ)
    · simp only [hδ, Upst.shift, e, hc]; rfl
    · simp only [hδ, Upst.shift, e, hc]; rfl
  have hb : State.bump (z.shift n) z.2.1 = State.bump δ z.2.1 := by
    simp only [State.bump]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    rw [hold r.own.1 (hz r hr)]
  have hx : X + x0 a.party = X + x0 a.party + δ z.1.committed.length a.party := by rw [hnew]; simp
  conv_lhs => rw [hb, hx]
  rw [enter_bump_fields (shift_om_only _ _) a.party a.transcript.afterCommit z.1.committed.length C κ.revealed (X + x0 a.party) z.2.1
    (fun S key ρ h => by show δ z.1.committed.length a.party = 0; rw [hnew]; rfl), fixed_map, Key.avg_map]
  refine avg_congr_support fun r hr => ?_
  have tg := leaves_fixed' g (enter_leaves _ z.2.1) r hr
  have hmk := makes_other z hI1 x0 z.2.1 z.2.2
  have sh : ∀ ω, Upst.shift ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), r.2, z.2.2)
      (update n z.makes ω) = δ := by
    intro ω
    refine (shift_of_tags (z := ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), r.2, z.2.2))
      (z' := ((⟨z.1.runs, z.1.tags, z.1.tables, z.1.committed ++ [(I, x0)]⟩ : World G), z.2.1, z.2.2)) rfl
      (fun no I' v' e hm => ?_) _).trans (shift_below _ fun k hk => ?_)
    · rcases tg with t | ⟨hb, τ, t, hτ⟩
      · exact firstTag_of_same t I'
      · refine firstTag_of_push t ?_
        rw [hτ]
        intro hII
        revert hm hb
        rw [rid_fst hII]
        cases a.transcript.afterCommit.task <;> simp
    · rw [hmk] at hk
      rw [update_of_ne (Nat.ne_of_lt hk), update_of_ne (Nat.ne_of_lt hk)]
  simp only [plant_split, sh, Key.avg_const]
  rw [addAt_append, addAt_congr (h := δ) (h' := z.shift n) 0 z.1.committed (fun i hi => by rw [zero_add]; exact hold i hi)]
  simp only [zero_add]
  rw [hnew, add_zero]

theorem pass_plant (g : Oracles) (z : Upst G) (a : PrepRun G) (κ : PrepResult G) (n : ℕ → Omega)
    (hz : ∀ b ∈ z.2.1.runs, b.own.1 < z.1.committed.length) (hk : ∃ k ∈ z.1.index a.transcript, k < G.maxRuns)
    (htag : ∀ I : SessionId G, (∃ ρ, I.1 = .keygen ρ) → z.1.committed.lookup I = none → z.2.1.firstTag I = none)
    (F : Response G × Upst G → ℝ≥0∞) (hF : ∀ s (y : Upst G), y.2.2 = true → F (s, y) = 0) :
    avg (passLaw World.ideal g (z.plant n) a κ) F =
      avg (passLaw World.ideal0 g z a κ) fun r => avg (unif Omega) fun ω => F (r.1, r.2.plant (update n z.makes ω)) := by
  have hP : (z.plant n).1.committed = addAt (z.shift n) 0 z.1.committed := rfl
  have hs : (z.plant n).2 = (z.2.1.bump (z.shift n), z.2.2) := rfl
  have ho : (z.plant n).1.own a = z.1.own a := rfl
  have drop : ∀ ω, z.plant (update n z.makes ω) = z.plant n := fun ω => plant_congr z fun k hk => update_of_ne (by omega) _ _
  unfold passLaw World.commit
  cases hI : a.transcript.sid with
  | none =>
    simp only [Option.elim, run_pure_pass, Key.avg_map, avg_pure]
    simp only [drop, Key.avg_const]
  | some I =>
    simp only [Option.elim]
    by_cases hl : (z.1.committed.lookup I).isSome
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
      have hl' : ((z.plant n).1.committed.lookup I).isSome := by rw [hP, addAt_lookup]; simpa using hl
      simp only [hl, hl', if_true, pure_bind, run_enter_map, Key.avg_map]
      set δ := z.shift n with hδ
      set N := List.idxOf I (List.map (fun x => x.1) z.1.committed) with hN
      set X := κ.out a.party (z.1.own a) + Pi.single Output.pad (padOver a.party (a.transcript.task.padSet a.party) (z.1.own a).streams Use.online) with hX
      rw [hP, addAt_fst, ← hN, addAt_take_countP' _ (fun x y e => by rw [e]) δ 0 N z.1.committed, addAt_lookup, ho, ← hX, ← hN, hv, hs]
      simp only [Option.map_some, Option.getD_some, zero_add]
      rw [show X + (v + δ N) a.party = (X + v a.party) + δ N a.party by rw [Pi.add_apply]; simp only [hX]; abel]
      have hz' : ∀ S key ρ, a.transcript.afterCommit.task = .reshare S key ρ → δ N a.party = 0 := by
        intro S key ρ ht
        rw [Transcript.after_t, Task.after_hand] at ht
        have e := lookup_getElem_idxOf hv
        rw [← hN] at e
        simp only [hδ, Upst.shift, e, rid_fst hI, ht]
      rw [enter_bump_fields (shift_om_only z n) a.party a.transcript.afterCommit N _ κ.revealed (X + v a.party) z.2.1 hz', fixed_map, Key.avg_map]
      have key : ∀ r ∈ (fixed g (State.enter realHooks ⟨a.party, a.transcript.afterCommit, N, List.countP
          (fun x => match x.1.1 with | Task.keygen _ => true | _ => false) (List.take N z.1.committed), κ.revealed, X + v a.party⟩
          z.2.1)).support, ∀ ω, Upst.plant (z.1, r.2, z.2.2) (update n z.makes ω) = ((z.plant n).1, State.bump (z.shift n) r.2, z.2.2) := by
        intro r hr ω
        have tg := leaves_fixed' g (enter_leaves _ z.2.1) r hr
        have sh : Upst.shift (z.1, r.2, z.2.2) (update n z.makes ω) = z.shift n := by
          refine (shift_of_tags (z := (z.1, r.2, z.2.2)) (z' := z) rfl (fun no I' v' e hm => ?_) _).trans (shift_below z (n := update n z.makes ω) (n' := n) fun k hk => update_of_ne (Nat.ne_of_lt hk) _ _)
          rcases tg with t | ⟨hb, τ, t, hτ⟩
          · exact firstTag_of_same t I'
          · refine firstTag_of_push t ?_
            rw [hτ]
            intro hII
            revert hm hb
            rw [rid_fst hII]
            cases a.transcript.afterCommit.task <;> simp
        rw [plant_split, sh]; rfl
      refine le_antisymm (avg_le_avg fun r hr => ?_) (avg_le_avg fun r hr => ?_)
      · simp only [key r hr, Key.avg_const]; exact le_rfl
      · simp only [key r hr, Key.avg_const]; exact le_rfl
    · have hl' : ¬ ((z.plant n).1.committed.lookup I).isSome := by rw [hP, addAt_lookup]; simpa using hl
      simp only [hl, hl', if_false, Bool.false_eq_true]
      simp only [mode']
      by_cases hsd : z.1.Sound Task.plan a.transcript
      · have hsd' : (z.plant n).1.Sound Task.plan a.transcript := hsd
        simp only [hsd, hsd', not_true_eq_false, and_false, if_false]
        have hk' : ∃ k ∈ (z.plant n).1.index a.transcript, k < G.maxRuns := hk
        simp only [hk, hk', if_true]
        unfold Above.pick
        simp only [later, StateT.run, bind, StateT.bind, Functor.map, StateT.map, Key.avg_bind', Key.avg_map, avg_pure']
        have hnone : z.1.committed.lookup I = none := Option.not_isSome_iff_eq_none.1 hl
        have hnone' : (addAt (z.shift n) 0 z.1.committed).lookup I = none := by rw [addAt_lookup, hnone]; rfl
        have hlen : (addAt (z.shift n) 0 z.1.committed).length = z.1.committed.length := by simp [addAt]
        rw [hP, hs]
        have ht' : ∀ x, List.take z.1.committed.length (addAt (z.shift n) 0 z.1.committed ++ [(I, x)]) =
            addAt (z.shift n) 0 z.1.committed := fun x => by rw [← hlen]; exact (append_new hnone' x).2.2
        have hown : ∀ P', (⟨z.1.runs, z.1.tags, z.1.tables, P'⟩ : World G).own a = z.1.own a := fun _ => rfl
        have hown' : ∀ P', (⟨(z.plant n).1.runs, (z.plant n).1.tags, (z.plant n).1.tables, P'⟩ : World G).own a =
            z.1.own a := fun _ => rfl
        simp only [(append_new hnone _).1, (append_new hnone _).2.1, (append_new hnone _).2.2, (append_new hnone' _).1,
          (append_new hnone' _).2.1, ht', hlen, Option.getD_some, hown, hown']
        rw [addAt_countP _ (fun x y e => by rw [e]) (z.shift n) 0 z.1.committed]
        rcases ht : a.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
        · have hI1 : I.1 = .keygen ρ := (rid_fst hI).trans ht
          have htg := htag I ⟨ρ, hI1⟩ hnone
          rw [Transcript.after_plain (Task.plain_of_make ht)]
          rw [show (z.plant n).1.ideal a κ = z.1.ideal a κ from rfl, ideal_avg_make z.1 a κ ρ ht]
          refine avg_congr_support fun v0 hv0 => ?_
          rw [Key.avg_comm]
          refine congrArg _ (funext fun π => ?_)
          conv_rhs => rw [Key.avg_comm]
          refine congrArg _ (funext fun ω => ?_)
          exact first_core_make g z n hz a κ hI1 htg ht v0 (ideal0_om z.1 a κ v0 hv0) π ω _ _ F
        all_goals
          have hI1 : ∀ ρ, I.1 ≠ .keygen ρ := by intro ρ h; rw [rid_fst hI, ht] at h; cases h
          have hnm : ∀ ρ, a.transcript.task ≠ .keygen ρ := by intro ρ h; rw [ht] at h; cases h
          rw [show (z.plant n).1.ideal a κ = z.1.ideal a κ from rfl, ideal_avg_other z.1 a κ hnm]
          refine avg_congr_support fun v0 _ => congrArg _ (funext fun π => ?_)
          exact first_core_other g z n hz a κ hI1 _ _ _ F
      · have hsd' : ¬ (z.plant n).1.Sound Task.plan a.transcript := hsd
        simp only [hsd, hsd', not_false_eq_true, and_true, if_true]
        simp only [later, StateT.run, bind, StateT.bind, Functor.map, StateT.map, Key.avg_bind', Key.avg_map, avg_pure']
        have hF' : ∀ s (w : World G) (st : State G), F (s, w, st, true) = 0 := fun s w st => hF s (w, st, true) rfl
        have hF'' : ∀ s (w : World G) (st : State G) n', F (s, Upst.plant (w, st, true) n') = 0 :=
          fun s w st n' => hF s _ rfl
        simp only [hF', hF'', Key.avg_const]
end MoulinHelped
