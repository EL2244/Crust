import MoulinMajority.Proof.Blame.Early
import MoulinMajority.Proof.EarlyGrow
import MoulinMajority.Proof.Findings.FamilyNeeds
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

def TabOwn (w : World G) : Prop := ∀ p ∈ w.tables, ∃ (c : ℕ) (a : PrepRun G), w.runs[c]? = some a ∧ a.transcript.sid = some p.1

theorem tabOwn_empty : TabOwn (World.empty : World G) := by
  intro p hp
  simp [World.empty] at hp

theorem tabOwn_moves (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {w : World G} (hw : w.Sane Task.plan) (ht : TabOwn w)
    {x : Move G} {y : x.Reply × World G} (h : Moves Task.plan w x y) : TabOwn y.2 := by
  have hg := grows_move hG hρ hw h
  have old : ∀ p ∈ w.tables, ∃ (c : ℕ) (a : PrepRun G), y.2.runs[c]? = some a ∧ a.transcript.sid = some p.1 := by
    intro p hp
    obtain ⟨c, a, ha, hr⟩ := ht p hp
    obtain ⟨b, hb, -, bt, bpast, -⟩ := hg.runs c a ha
    exact ⟨c, b, hb, by rw [rid_grows bt bpast (by rw [hr]; rfl), hr]⟩
  rcases Stop.moves_tables h with e | ⟨c, r, p, a, kk, I, T, rfl, ha, hh, hI, hl, e⟩
  · intro q hq; rw [e] at hq; exact old q hq
  · intro q hq
    rw [e] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · obtain ⟨μ, hμ⟩ := h
      rw [← hμ, answer_reply (ρ := Task.plan) (μ := μ) w ha hh]
      generalize hw1 : w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ = w₁
      have hr1 : w₁.runs = w.runs := by rw [← hw1]; exact (drawn_id μ w _).2
      set v : ℕ → Pair := (if Draws a then μ.dither w₁ (took a r) else pure a.own.2 : Id (ℕ → Pair)) with hv
      obtain ⟨b', -, hdg, hruns, -⟩ := settle_id μ w₁ c (heard a r p v) kk
      have hlt : c < w₁.runs.length := by rw [hr1]; exact (List.getElem?_eq_some_iff.1 ha).1
      refine ⟨c, b', ?_, ?_⟩
      · show (w₁.settle μ c (heard a r p v) kk).2.runs[c]? = some b'
        rw [hruns, List.getElem?_set_self hlt]
      · rw [hdg]; exact hI
    · exact old q hq

theorem tabOwn_steady (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {U : Above G} {μ : Mode G (Laws U)} :
    Steady μ (fun z : St U => z.1.Sane Task.plan ∧ TabOwn z.1) :=
  fun x z hz r hr => ⟨sane_steady hG hρ x z hz.1 r hr, tabOwn_moves hG hρ hz.1 hz.2 (moves_of hG hρ hr)⟩

theorem tabOwn_reach (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {g : Oracles} {z : St (later G g)}
    (h : Reaches g (.empty, GameState.init.2, false) z) : z.1.Sane Task.plan ∧ TabOwn z.1 := by
  induction h with
  | refl => exact ⟨(keeps G Task.plan hG hρ).1, tabOwn_empty⟩
  | tail _ hs ih =>
    obtain ⟨x, y, hy⟩ := hs
    exact tabOwn_steady hG hρ x _ ih (y, _) hy

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons q l ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h
      have : a = q.1 := by simpa using e
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem freshFirst_of (planned : Planned) : FreshFirst := by
  intro G g S key K m z hG hz ht
  have hρ : Fitting (G := G) Task.plan := planned G hG
  obtain ⟨hsane, htab⟩ := tabOwn_reach hG hρ hz
  have hb : (batchTask S key K).Batch := ⟨ht, S.toFinset, key, K, rfl⟩
  refine (startStep G (later G g) (realMode G g) (batchTask S key K) m z hG hρ hb hsane).both (tabOwn_steady hG hρ)
    ⟨hsane, htab⟩ fun y m₁ z₁ hI hQ hns => ?_
  set t := batchTask S key K with ht'
  set c : Party G → ℕ := fun j => (y.2.2 j).1 with hc
  let r0 : Broadcast G := { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 }
  let v : View G := RoundLog.reply t {} y.1 (bodies y.2.1) r0 0
  let h : RoundLog G := { rounds := [(bodies y.2.1, v)] }
  have tied : Tied t h c m₁ z₁.1 := hQ.2.2 hns h v rfl (reply_formed (h₀ := {}) rfl _ _ _ nofun) (by rw [reply_r]; rfl)
  have hruns : ∀ j ∈ t.parties \ G.corrupt, ∃ a, z₁.1.runs[c j]? = some a ∧ a.party = j ∧ a.transcript.task = t ∧ a.transcript.past = [] := by
    intro j hj
    obtain ⟨-, a, ha, hs, hd, -⟩ := tied.runs j hj
    exact ⟨a, ha, hs, by rw [hd]; rfl, by rw [hd]; rfl⟩
  refine ⟨?_, ?_, hruns, ?_⟩
  · by_contra hne
    obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨c', a', ha', hrid⟩ := hI.2 (batchRid t c, T) (mem_of_lookup hT)
    have hne' : a'.transcript.past ≠ [] := by intro e; simp [Transcript.sid, e] at hrid
    have hn := rid_nonce_own hI.1 ha' hne' hrid
    simp only [batchRid] at hn
    split_ifs at hn with h1 h2
    · obtain ⟨a, ha, -, -, h0⟩ := hruns a'.party h2
      simp only [Option.some.injEq, Sum.inl.injEq] at hn
      rw [hn, ha'] at ha
      cases ha
      exact hne' h0
    · simp at hn
  · intro j n hjn
    simp only [batchRid] at hjn
    split_ifs at hjn with h1 h2
    · simp only [Option.some.injEq, Sum.inl.injEq] at hjn
      rw [← hjn]
      exact (tied.runs j h2).1
    · simp at hjn
  · intro j hj j' hj' e
    obtain ⟨a, ha, hs, -⟩ := hruns j hj
    obtain ⟨a', ha', hs', -⟩ := hruns j' hj'
    rw [e, ha'] at ha
    cases ha
    rw [← hs, hs']

end MoulinMajority.Find
