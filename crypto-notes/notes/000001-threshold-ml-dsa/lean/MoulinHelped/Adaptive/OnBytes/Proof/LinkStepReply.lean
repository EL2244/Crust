-- Counterpart under static corruption: `MoulinHelped.Proof.LinkStepReply`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepIdeal
import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepTake
import MoulinHelped.Adaptive.Static.Proof.Packed.SumThin
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {tabs : Tabs G} {names names' : ℕ → Party G → Prop} {w w' : World G} {a a' : PrepRun G} {e : ℕ}
  {r : Broadcast G} {p : Private G} {s : State G}

theorem avgB {β γ : Type} (q : PMF β) (f : β → PMF γ) (φ : γ → ℝ≥0∞) : avg (q.bind f) φ = avg q fun b => avg (f b) φ := avg_bind q f φ
theorem avgM {β γ : Type} (q : PMF β) (f : β → γ) (φ : γ → ℝ≥0∞) : avg (q.map f) φ = avg q fun b => φ (f b) := avg_map q f φ
abbrev played [Bad] : (x : Move G) → GameState G → X (x.Reply × GameState G) := host (mode realHooks fun _ _ _ => pure 0)
theorem bare_word [Bad] {x d v} (ha : w.runs[e]? = some a) (h : a.heard r p = some (.inl x)) :
    replyEarly e r p d v w s = pure (x, { w with runs := w.runs.set e { a with wait := none } }, s) := by
  simp only [replyEarly, ha, h]; rfl
def moved (a : PrepRun G) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) : PrepRun G := let n := a.transcript.past.length
  { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none
           own := (⟨if n = 0 then p.named else a.own.1.named, a.transcript.task.receives n a.own.1.received p.received, ∅⟩, if n = 1 then d else a.own.2) }
theorem bare_go [Bad] {y d v} (ha : w.runs[e]? = some a) (h : a.heard r p = some (.inr y)) :
    replyEarly e r p d v w s = settled (given v) w e (moved a r p d) y s := by
  simp only [replyEarly, ha, h]; rfl
theorem played_go [Bad] {y I} (ha : w.runs[e]? = some a) (h : w.hears e r p = some (.inr y)) (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) :
    played (.reply e r p) (w, s) = (if w.tables.lookup I = none then (fun T => (I, T) :: w.tables) <$> sample (unif (Table G))
      else pure w.tables) >>= fun tabs => (if Draws a then nth <$> sample (each 64 fun _ => dither a.transcript.task.roundingRow) else pure a.own.2) >>=
        fun v => settled realHooks { w with tables := tabs } e (heard a r p v) y s := by
  unfold played host
  rw [answer_reply _ _ _ ha h, World.drawn]
  simp only [hI]
  by_cases c : w.tables.lookup I = none
  · rw [if_neg (by simp [c]), if_pos c]
    by_cases d : Draws a
    · simp only [if_pos d]; rfl
    · simp only [if_neg d]; rfl
  · rw [if_pos (Option.isSome_iff_ne_none.2 c), if_neg c]
    by_cases d : Draws a
    · simp only [if_pos d]; rfl
    · simp only [if_neg d]; rfl
theorem same_mask (l : Link G) (o i j : Party G) (x : PairStreams) : Same l.task l.party o (mask l o i j x) x := by
  refine ⟨funext fun n => by simp [mask], fun h => ⟨fun b => ⟨?_, ?_⟩, ?_, fun f n => ?_⟩⟩
  all_goals first | (funext n; simp [mask, h, Link.streamId, StreamId.input]) | simp [mask, h, Link.streamId, StreamId.input]
theorem Same.rfl {t : Task G} {i j : Party G} {x : PairStreams} : Same t i j x x := ⟨by rfl, fun _ => ⟨fun _ => ⟨by rfl, by rfl⟩, by rfl, fun _ _ => by rfl⟩⟩
theorem rid_cons (h : a.transcript.past ≠ []) : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = a.transcript.sid := by
  obtain ⟨x, l, e⟩ := List.exists_cons_of_ne_nil h
  simp only [Transcript.sid, e, List.getLast?_cons_cons]
variable (k : Kit G) (g : (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z)
theorem fixed_ora {β : Type} (q : X β) : fixed g (onOra q) = fixed (fun z => g (.inl z)) q := fixed_via _ _ _ (fun _ => rfl) q
theorem ite_bind' {Q : Type} {R : Q → Type} {β γ : Type} (c : Prop) [Decidable c] (x y : Prog Q R β) (f : β → Prog Q R γ) :
    (if c then x else y) >>= f = if c then x >>= f else y >>= f := by split_ifs <;> rfl
theorem reply_le [Bad] (hG : G.Ok) (h : WRel names tabs w w') {l : Link G} {nm : Party G → Option (PairStreams × PairStreams)} (ha : w.runs[e]? = some a)
    (hw : a.wait.isSome) (hs : a.party = l.party) (ht : a.transcript.task = l.task) (hn : l.n = a.transcript.past.length + 1)
    (h2 : l.n ≤ 2 → ∃ y, a.heard r p = some (.inr y))
    (hl : Logged a w.tags (fun j => l.n = 3 → ¬ names e j ∧
      ∀ e', ∀ b ∈ w.runs[e']?, b.party = j → b.transcript.sid = a.transcript.sid → ¬ names e' a.party) r p)
    (h1 : l.n = 1 → r.nonces a.party = .inl e ∧ (∀ j i, r.nonces j = .inl i → i < w.runs.length) ∧
      (∀ j ∈ l.apart, j ∈ G.corrupt ∨ l.task matches .keygen _) ∧ ∀ j ∈ others l, j ∈ G.corrupt → j ∈ l.apart)
    (hd : l.n = 2 → l.seeds.length = seedCount l.task a.party)
    (hc : l.wide.isSome ↔ l.n = 23 ∧ l.task matches .keygen _)
    (hv : l.task matches .keygen _ → ∀ κ, a.heard r p = some (.inr (.done κ)) → l.n = 23)
    (hnm : l.n = 1 → ∀ j, (nm j ≠ none ↔ j ∈ others l ∧ j ∈ l.apart) ∧ (nm j ≠ none → names' e j))
    (mono : ∀ e j, names e j → names' e j) {F : Response G × GameState G → Tabs G → ℝ≥0∞} {F' : Response G × GameState G → ℝ≥0∞}
    (hF : ∀ x w₁ w₁' s₁ tabs₁, WRel names' tabs₁ w₁ w₁' → (∀ I, ¬ Real I → tabs₁.lookup I = tabs.lookup I) →
      F (x, (w₁, s₁)) tabs₁ ≤ F' (x, (w₁', s₁))) :
    (avg (fixed g (if l.n = 1 ∧ tabs.lookup (ridOf l.task r) = none then (fun T => (ridOf l.task r, T) :: tabs) <$> sample (unif (Table G))
      else pure tabs)) fun tabs₁ =>
    avg (fixed g (if l.n = 2 then l.seeds.mapM fun _ => sample ((unif (Fin 8 → Stream)).map fun v => ditherOf l.task.roundingRow (nth v)) else pure [])) fun d =>
    avg (fixed g (if l.wide.isSome then sample ((unif (Fin 4 → Stream)).map MoulinHelped.wideOf) else pure 0)) fun v =>
    let T := (tabs₁.lookup (ridOf l.task r)).getD 0
    avg (fixed (fun z => g (.inl z)) (replyEarly e r { p with named := fun j => (nm j).or (if l.n = 1 ∧ j ∈ others l then
      some (mask l j l.party j (T l.party j), mask l j j l.party (T j l.party)) else none) } (d.getD · 0) v w s)) (F · tabs₁)) ≤
      avg (fixed (fun z => g (.inl z)) (played (.reply e r { p with named := nm }) (w', s))) F' := by
  obtain ⟨a', ha', u⟩ := h.get ha
  have hears : w'.hears e r { p with named := nm } = a.heard r p := by
    have := take_eq (a' := a') (apart := fun j => a'.transcript.past.length = 2 ∧ w'.KeysDiffer a' j) (p' := { p with named := nm }) (p'' := p)
      u.eq hl (fun j jc o x => by
        obtain ⟨o1, o2⟩ := o (by rw [hn, ← u.dg, x.1])
        rcases x.2 with y | ⟨b', hb, y⟩
        · exact (u.names j y).elim o1 fun q => q.elim jc (u.stands hw)
        · obtain ⟨e', he'⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some hb)
          obtain ⟨b, hb₀, ub⟩ := h.get' he'
          have f := List.find?_some hb
          simp only [decide_eq_true_eq] at f
          exact o2 e' b hb₀ (ub.seat ▸ f.1) (by rw [← ub.dg, ← u.dg]; exact f.2.2) (u.seat ▸ (ub.names _ y).elim id fun q =>
            q.elim (fun q => absurd (u.seat ▸ q) (u.stands hw)) fun q => absurd ((ub.seat ▸ f.1 : b.party = j) ▸ q) jc)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp only [World.hears, ha', h.tags, this, Option.bind_eq_bind, Option.bind_some]
    rcases a.heard r p with _ | y
    · rfl
    · refine congrArg some (if_neg fun c => c.2 ?_)
      have := h1 (by rw [hn, ← u.dg, c.1])
      exact ⟨u.seat ▸ this.1, h.len ▸ this.2.1⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (heard_some (r := r) (p := p) hw (u.sent hw))
  rw [hy] at hears
  rcases y with x | y
  · have n2 : ¬ l.n ≤ 2 := fun c => by obtain ⟨y, e⟩ := h2 c; rw [hy] at e; cases e
    rw [if_neg fun c => n2 (by omega), if_neg fun c => n2 (by omega)]
    have bw (nd d v) := bare_word (p := { p with named := nd }) (s := s) (d := d) (v := v) ha hy
    simp only [fixed_pure, avg_pure, bw]
    rw [avg_const, played, host, answer_reply_word _ _ _ ha' hears]
    exact le_of_le_of_eq (hF _ _ _ _ _ (by simpa [← h.tables] using (h.quit u).mono mono fun _ _ c => c) fun _ _ => rfl)
      (avg_pure (x, ({ w' with runs := w'.runs.set e { a' with wait := none } }, s)) F').symm
  obtain ⟨κ, hκ, lst, rfl⟩ := heard_inr hy
  obtain ⟨I, hI, hI'⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I ∧
      (if l.n = 1 then I = ridOf l.task r else ∃ T, tabs.lookup I = some T ∧ a.transcript.sid = some I) := by
    by_cases c : a.transcript.past = []
    · exact ⟨ridOf l.task r, by rw [c, ht]; rfl, by rw [if_pos (by rw [hn, c]; rfl)]⟩
    · obtain ⟨I, hI⟩ : ∃ I, a.transcript.sid = some I := by
        obtain ⟨x, t, e⟩ := List.exists_cons_of_ne_nil c
        exact ⟨_, by simp only [Transcript.sid, e, List.getLast?_cons]; rfl⟩
      obtain ⟨T, hT, -⟩ := u.keys I hI
      exact ⟨I, (rid_cons c).trans hI, by rw [if_neg (by rw [hn]; simpa using c)]; exact ⟨T, by rw [← lookup_realOf (real_of_lookup hT)]; exact hT, hI⟩⟩
  rw [played_go ha' hears (u.dg ▸ hI), h.tables]
  simp only [fixed_bind, avgB]
  have hR : Real I := by
    by_cases c : l.n = 1
    · rw [if_pos c] at hI'; subst hI'; exact real_rid (ht ▸ u.ok) r
    · rw [if_neg c] at hI'; obtain ⟨T, hT, hI₀⟩ := hI'; obtain ⟨T', hT', -⟩ := u.keys I hI₀; exact real_of_lookup hT'
  have rest (tabs₁ : Tabs G) (grow : ∀ I T, tabs.lookup I = some T → tabs₁.lookup I = some T)
      (pads : ∀ I, ¬ Real I → tabs₁.lookup I = tabs.lookup I) (T) (hT : tabs₁.lookup I = some T)
      (nd : Party G → Option (PairStreams × PairStreams)) (hnd : l.n = 1 → ∀ j, nd j = (nm j).or
        (if j ∈ others l then some (mask l j l.party j (T l.party j), mask l j j l.party (T j l.party)) else none)) :
      avg (fixed g (if l.n = 2 then l.seeds.mapM fun _ => sample ((unif (Fin 8 → Stream)).map fun v => ditherOf l.task.roundingRow (nth v))
        else pure [])) (fun d => avg (fixed g (if l.wide.isSome then sample ((unif (Fin 4 → Stream)).map MoulinHelped.wideOf)
          else pure 0)) fun v => avg (fixed (fun z => g (.inl z)) (replyEarly e r { p with named := nd } (d.getD · 0) v w s))
            fun y => F y tabs₁) ≤
      avg (fixed (fun z => g (.inl z)) (if Draws a' then nth <$> sample (each 64 fun _ => dither a'.transcript.task.roundingRow) else pure a'.own.2))
        fun v => avg (fixed (fun z => g (.inl z)) (settled realHooks { w' with tables := realOf tabs₁ } e (heard a' r { p with named := nm } v) (κ r lst) s))
          F' := by
    have one (d d' : ℕ → Pair) (hdd : ∀ c < seedCount a.transcript.task a.party, (if a.transcript.past.length = 1 then d else a.own.2) c = d' c) :
        avg (fixed g (if l.wide.isSome then sample ((unif (Fin 4 → Stream)).map MoulinHelped.wideOf) else pure 0))
          (fun v => avg (fixed (fun z => g (.inl z)) (replyEarly e r { p with named := nd } d v w s))
            fun y => F y tabs₁) ≤
        avg (fixed (fun z => g (.inl z)) (settled realHooks { w' with tables := realOf tabs₁ } e (heard a' r { p with named := nm } d') (κ r lst) s))
          F' := by
      simp only [bare_go (p := { p with named := nd }) ha hy, apply_ite (fixed g), fixed_sample', fixed_pure]
      refine settled_le (F := fun y => F y tabs₁) (F' := F') (C := l.wide.isSome)
        _ hG (h.mono mono grow) (a := moved a r _ d) ?_ (u.stands hw) hI (u.flow κ hκ r lst) s
        (fun κ' c => by
          rw [show (moved a r { p with named := nd } d).transcript.task = l.task from ht]
          exact ⟨fun c => (hc.1 c).2, fun m => hc.2 ⟨hv m κ' (c ▸ hy), m⟩⟩) fun x w₁ w₁' s₁ c => hF _ _ _ _ _ c pads
      refine ⟨by rw [u.eq]; rfl, u.ok, by simp only [moved, heard, u.dg, u.handed], hdd, fun _ c => (by cases c), fun J hJ => ?_,
        fun j c => ?_, fun c => (by cases c), fun c => (by cases c)⟩
      · obtain rfl : J = I := (Option.some.inj (hI.symm.trans hJ)).symm
        refine ⟨T, by rw [lookup_realOf hR]; exact hT, ?_⟩
        by_cases c : l.n = 1
        · have n0 : a.transcript.past.length = 0 := by omega
          refine ⟨fun j => (nd j).getD 0, fun j hj => ?_, fun j hj => ?_⟩
          · have : j ∈ others l := by simpa only [moved, others, Link.others, ht, hs] using hj
            simp only [moved, n0, if_true, hnd c j, if_pos this]
            cases nm j <;> rfl
          · have o : j ∈ others l := by simpa only [moved, others, Link.others, ht, hs] using hj
            simp only [moved, heard, u.dg, u.seat, n0, if_true, hnd c j, if_pos o, ht, hs]
            rcases hj' : nm j with _ | x
            · have : j ∉ G.corrupt := fun m => ((hnm c j).1.2 ⟨o, (h1 c).2.2.2 j o m⟩) hj'
              simp only [ite_self, Option.getD_none, if_neg this, Option.none_or, Option.getD_some]
              exact ⟨same_mask .., same_mask ..⟩
            · have np := ((hnm c j).1.1 (by simp [hj'])).2
              have : j ∈ G.corrupt ∨ l.task matches .keygen _ ∨ j ∈ l.task.receivers ∨ l.party ∈ l.task.receivers :=
                ((h1 c).2.2.1 j np).imp_right .inl
              rw [if_pos (by exact this)]
              exact ⟨Same.rfl, Same.rfl⟩
        · rw [if_neg c] at hI'
          obtain ⟨T', hT', hJ'⟩ := hI'
          obtain ⟨T'', hT'', x, u1, u2⟩ := u.keys _ hJ'
          obtain rfl : T'' = T := Option.some.inj ((grow _ _ (by rw [← lookup_realOf (real_of_lookup hT'')]; exact hT'')).symm.trans hT)
          have n0 : a.transcript.past.length ≠ 0 := by omega
          exact ⟨x, by simpa only [moved, if_neg n0] using u1, by simpa only [moved, heard, u.dg, if_neg n0] using u2⟩
      · simp only [heard, u.dg] at c
        split_ifs at c with n0
        · exact .inl ((hnm (by omega) j).2 fun q => c (by simp only [q, ite_self]))
        · exact (u.names j c).imp_left (mono _ _)
    by_cases c : l.n = 2
    · have n1 : a.transcript.past.length = 1 := by omega
      rw [if_pos c]
      by_cases dr : Draws a'
      · have dr' := dr; rw [Draws, u.dg, u.seat] at dr'
        have K : l.seeds.length ≤ 64 := by
          rw [hd c, seedCount, ← ht, if_pos dr'.2.1]
          have ok := u.ok
          rcases ht' : a.transcript.task with _ | ⟨_, _, K⟩ | _ <;> rw [ht'] at ok dr'
          exacts [(dr'.2.2 rfl).elim, by have : K.attempts ≤ 32 := ok.2.2.2.2.1; simp only [Task.candidates, Task.audits, Task.attempts]; split_ifs <;> omega,
            (dr'.2.2 rfl).elim]
        rw [if_pos dr, fixed_map, fixed_sample', avgM, u.dg, ht, Byte.dither_law _ (Task.narrow_short _)]
        exact avg_mapM g _ _ 64 K _ _ fun d v hdv => one _ _ fun c' hc => by
          rw [if_pos n1]; exact hdv c' (by rwa [hd c, ← ht])
      · have z : seedCount a.transcript.task a.party = 0 := by
          rw [Draws, u.dg, u.seat] at dr; unfold seedCount; split_ifs with q
          · by_contra m
            refine dr ⟨n1, q, fun z => m ?_⟩
            rw [Task.cands_plain (Task.plain_of_tries u.ok z), z]
          · rfl
        rw [if_neg dr, List.length_eq_zero_iff.1 ((hd c).trans (ht ▸ z)), List.mapM_nil, fixed_pure, fixed_pure, avg_pure, avg_pure]
        exact one _ _ fun c' hc => by omega
    · rw [if_neg c, if_neg fun d : Draws a' => c (by rw [hn, ← u.dg, d.1]), fixed_pure, fixed_pure, avg_pure, avg_pure]
      exact one _ _ fun c' hc => by rw [if_neg (by omega)]; exact u.dith c' hc
  by_cases c : l.n = 1
  · rw [if_pos c] at hI'; subst hI'
    have hr := real_rid (ht ▸ u.ok) r
    rw [lookup_realOf hr]
    rcases hT : tabs.lookup (ridOf l.task r) with _ | T
    · rw [if_pos ⟨c, rfl⟩, if_pos rfl]
      simp only [fixed_map, fixed_sample', avgM]
      refine avg_le_avg fun T _ => ?_
      rw [← realOf_cons_real hr]
      refine rest ((ridOf l.task r, T) :: tabs) (fun J T' q => ?_)
        (fun J q => by rw [List.lookup_cons, (beq_eq_false_iff_ne.2 fun m : J = ridOf l.task r => q (m ▸ hr))]) T (by simp) _ fun _ j => by simp [c]
      rw [List.lookup_cons, (beq_eq_false_iff_ne.2 fun m => by rw [m, hT] at q; cases q)]; exact q
    · rw [if_neg (c := l.n = 1 ∧ some T = none) fun q => (by cases q.2), if_neg (c := some T = none) fun q => (by cases q),
        fixed_pure, fixed_pure, avg_pure, avg_pure]
      exact rest tabs (fun _ _ q => q) (fun _ _ => rfl) T hT _ fun _ j => by simp [c, hT]
  · rw [if_neg c] at hI'
    obtain ⟨T, hT, -⟩ := hI'
    rw [lookup_realOf hR, if_neg fun q => c q.1, if_neg (c := tabs.lookup I = none) fun q => (by rw [hT] at q; cases q), fixed_pure, fixed_pure, avg_pure, avg_pure]
    exact rest tabs (fun _ _ q => q) (fun _ _ => rfl) T hT _ fun q => (c q).elim
end MoulinHelped.Adaptive.OnBytes.Linking.Step
