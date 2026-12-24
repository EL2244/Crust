import MoulinHelped.Witness.Bytes.CtlGateBatchRun
import MoulinHelped.Witness.OnBytes.MachSLen
import MoulinHelped.Witness.OnBytes.MachV
import MoulinHelped.Witness.OnBytes.RunBytesAll
noncomputable section
namespace MoulinHelped.ByteMove.Run.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs hashOf Does keyOf)

variable {tab : Wit.Tab kit} {h : Bytes → Dig} {S : Script} {L : Low Below S.g h}

def EndsE {g} (L : Low Below g h) : Prop := ∀ (l : Link Tri) m e keys d z, l.runBelow = .inl e → Does g (.abort e) (L.core m) (.disclosed keys d) z →
  (∀ x ∈ l.seeds, L.named m x) → (∀ i ∈ l.task.partners l.party, L.named m (l.runs i)) →
  ∃ y m', L.act (.abort l) m (some y) m' ∧ y.length = 64 * (l.seeds.length + (l.task.partners l.party).length) ∧ L.core m' = z

theorem does_stop' {o : Oracles} {w : World Tri} {s : State Tri} {c a} (hc : w.runs[c]? = some a)
    (u : a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit) :
    ∃ keys d w', Does o (.abort c) (w, s) (.disclosed keys d) (w', s) :=
  ⟨_, _, _, does_of (by rw [answer_stop, hc]; dsimp only; rw [if_pos (by exact u)]; exact sup_pure _)⟩

theorem ends_e_mach (St : Streams) (g : Oracles) (rid : Dig) : EndsE (machLow St g (machH rid)) := by
  intro l m e keys d z he hd hs hr
  exact ⟨_, _, machs_stop (machTab St g (machH rid)) g (machv_oraTab St g _) l e he m.1.2 m.2 keys d z hd,
    machs_stop_len m.2 l hs hr, rfl⟩

theorem gb_reply_stopE (W : Walks) (sd : Sound tab L) (home : S.key.committee = 0) (st : Steps S L)
    (hr : ∀ parts, hashOf h "rid" parts = List.ofFn S.rid) (en : EndsE L) {w₃ : Wires Tri} {m m₃ : Below} {l₀ : Link Tri}
    (ν : Sit → Bytes) (nl : ∀ i, (ν i).length = 64) (mates : ∀ i, ∃ l ∈ w₃.links, l.party = i ∧ l.nonce = ν i)
    (hl : w₃.links[3]? = some l₀) (runs : (L.core m).1.runs.length = 3)
    (core3 : (L.core m₃).1 = (((L.core m).1.begun Task.plan (gbSeat 0 (by decide)) (gbT S)).begun Task.plan (gbSeat 1 (by decide)) (gbT S)).begun
        Task.plan (gbSeat 2 (by decide)) (gbT S))
    (r1 : l₀.party = gbSeat 0 (by decide)) (r2 : l₀.task = gbT S) (r4 : l₀.runBelow = .inl 3) (r6 : l₀.n = 0) (r7 : l₀.attempts = 0)
    (r8 : l₀.start = 0) (r9 : l₀.last = {}) (r10 : l₀.isOpen) (r11 : l₀.nonce = ν (gbSeat 0 (by decide))) (r12 : l₀.fast = false)
    (named : ∀ x ∈ l₀.seeds, L.named m₃ x) :
    ∃ (y₃ y₄ : Bytes) (w₄ w₅ : Wires Tri) (m₄ m₅ : Below) (l : Link Tri),
      Wit.Answers kit tab ((w₃, m₃.1), m₃.2) (.reply 3 (gbCommon S ν) (gbPrivate S)) (some y₃) ((w₄, m₄.1), m₄.2) ∧
      Wit.Answers kit tab ((w₄, m₄.1), m₄.2) (.abort 3) (some y₄) ((w₅, m₅.1), m₅.2) ∧
      w₅.links[3]? = some l ∧ l.isOpen = false ∧ w₅.links.length = w₃.links.length ∧
      (L.core m₄).2 = (L.core m₃).2 ∧ w₄.stored = w₃.stored ∧ (L.core m₅).2 = (L.core m₄).2 ∧ w₅.stored = w₄.stored := by
  let j : Sit := gbSeat 0 (by decide)
  let t : Task Tri := gbT S
  have mate (i : Sit) : ∃ l', w₃.links.find? (fun x => decide (x.party = i ∧ ν i = x.nonce)) = some l' := by
    obtain ⟨l, ml, sl, nl'⟩ := mates i
    exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨l, ml, decide_eq_true ⟨sl, nl'.symm⟩⟩)
  choose mt hm using mate
  obtain ⟨y₂, w₂, m₂, said, l₂, t₂, kp, ⟨⟨bd, rfl⟩, same₂, a₂, ha, wt⟩, -, -, e₂, w₂', -, -, s₂, at₂, op, rn, rc₂⟩ :=
    W.2.2.1 _ S.g h L w₃ m₃ t (fun _ _ => {}) ν (fun _ _ => []) l₀.parts (fun i => (mt i).first) 3 j 0 l₀
      (fun y z => (∃ b, y = .sent b) ∧ z.2 = (L.core m₃).2 ∧ ∃ a ∈ z.1.runs[3]?,
        a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit)
      (.inr ⟨_, home, rfl⟩) (by show 0 + 1 < t.rounds.length + t.attempts; rw [show t.attempts = 4 from rfl]; omega) nl hl
      ⟨r1, r2, rfl, r6, r7, r8, r11, fun e => by omega, r12⟩ r10 r9 (fun _ i => ⟨_, hm i, rfl, fun e => by cases e⟩)
      fun l' s₁ wt at₁ _ c => by
        have run : (L.core m₃).1.runs[3]? = some ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (t.plan.party t j).cont, none⟩ := by
          rw [core3]; simp [World.begun, runs]; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨m', a', c', kp⟩ := st.1 l' (heard t (at' t 0) (fun _ => {}) ν (ridOf ν h l₀.parts) (some fun i => (mt i).first))
          ⟨fun _ => none, handOf t (at' t 0) (fun _ => {}) j, ∅⟩ s₁ 3 _ _ (at₁.trans r4) (.inr ⟨_, home, wt.2.1⟩)
          (fun e => by rw [wt.2.2.2.1] at e; cases e)
          (by rw [(wt.2.2.2.2.2.2.2.1 le_rfl).1, ridOf, hr]; simp)
          (by rw [c]; exact bare_reply run (heard_ok _ _ _ rfl rfl (fun e => by cases e) rfl) (sup_pure _))
        refine ⟨_, m', a', kp, ⟨_, rfl⟩, by rw [c'], ?_⟩
        rw [c']
        exact ⟨_, List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 run).1), rfl, by show 4 ≠ 0; decide,
          by simp [took', Run.send], fun y e => by cases e; simp⟩
  rw [same₂, if_neg (lt_irrefl _), r4] at at₂
  rw [if_pos rfl] at rn
  obtain ⟨keys, d, wz, ds⟩ := does_stop' (o := S.g) (s := (L.core m₂).2) ha wt
  obtain ⟨y₃, m₄, a₃, -, c₄⟩ := en l₂ m₂ 3 keys d _ at₂ ds (fun x mx => kp.2 x (named x (s₂ ▸ mx))) (by rw [w₂'.2.1, w₂'.1]; exact rn)
  have hl₂ : w₂.links[3]? = some l₂ := by rw [e₂]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hl).1
  refine ⟨y₂, y₃, w₂, { w₂ with links := w₂.links.set 3 { l₂ with isOpen := false } }, m₂, m₄, { l₂ with isOpen := false },
    answers sd trivial t₂, answers sd (x := .abort 3) (w' := { w₂ with links := w₂.links.set 3 { l₂ with isOpen := false } }) (m' := m₄)
      trivial ?_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hl₂).1, rfl, by simp [e₂], same₂, ?_, by rw [c₄], rfl⟩
  show Approvals.Path _ (w₂.answer kit (.abort 3)) _ _ _
  rw [stop_eq hl₂ ((op _ rfl).2 (.inr (by decide)))]
  exact ⟨_, _, a₃, rfl, rfl⟩
  rw [rc₂, same₂, if_neg (lt_irrefl _), List.nil_append]

end MoulinHelped.ByteMove.Run.OnBytes
