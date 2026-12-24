import ExactSeeds.Robust.Proof.Join.AccountsTrailsBooks
/-! The rounds in a trail hold the messages of the present store. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup
open ExactSeeds.Robust.Proof.Acc (Soft Lasts leaves_when)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)

namespace Trail
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (μ : G.Streams) (fits : G.Fits)
/-- A batch that waits belongs to an honest party, which is not ready on it. -/
def Firm (i : G.H) (p : J.Party) : Prop := ∀ b, p.mind.joined b = some true → i ∉ G.corrupt ∧ ¬ Rdy p.books b
/-- The invariant of one party, in a state with these known streams and seats. -/
def Holds (kn : Option (G.Streams × (G.H → G.Wires))) (tl : G.tallies.State) (i : G.H) (books : List J.Book) (m : G.Mem noRule) : Prop :=
  One.Good (X := runs H a s fits) (Rdy books) (Seen books) (i ∉ G.corrupt ∧ kn ≠ none) i
    (Engine.store (points books (Setup.State.key a s (⟨kn, fun _ => ⟨0, [], (Robust.State.start ()).party i, Notes.start⟩, tl⟩ : J.State) i))
      (labelled books (μ.mix (kn.elim μ (·.1)))) i) m tl
def Inv (st : J.State) : Prop := (∀ i, Firm i (st.party i)) ∧
  (Twice st ∨ ∀ i, Holds H a s μ fits st.known st.tally i (st.party i).books (mem (st.party i).books (st.party i).notes))
/-- What a step gives. -/
def Ends (st st' : J.State) : Prop := Inv H a s μ fits st' ∧ (Twice st → Twice st') ∧
  ∀ i, (st'.party i).notes.proved = (st.party i).notes.proved ∧ (st'.party i).notes.signed = (st.party i).notes.signed
variable {H a s μ fits} {st : J.State} {i : G.H}
theorem Ends.refl (k : Inv H a s μ fits st) : Ends H a s μ fits st st := ⟨k, id, fun _ => ⟨rfl, rfl⟩⟩
theorem put_inv (k : Inv H a s μ fits st) {p : J.Party} {tl : G.tallies.State} (l : Later (st.party i).books p.books) (f : Firm i p)
    (L : Lasts (X := runs H a s fits) st.tally tl)
    (g : ¬ Twice st → Holds H a s μ fits st.known tl i (st.party i).books (mem (st.party i).books p.notes)) :
    Inv H a s μ fits { st.put i p with tally := tl } ∧ (Twice st → Twice ({ st.put i p with tally := tl } : J.State)) := by
  have self : (({ st.put i p with tally := tl } : J.State).party i) = p := update_self ..
  have other {j} (c : j ≠ i) : (({ st.put i p with tally := tl } : J.State).party j) = st.party j := update_of_ne c ..
  have tw : Twice st → Twice ({ st.put i p with tally := tl } : J.State) := fun ⟨j, b⟩ => ⟨j, by
    by_cases c : j = i
    · subst c; rw [self]; exact l.both b
    · rw [other c]; exact b⟩
  refine ⟨⟨fun j => ?_, Classical.by_cases .inl fun n => .inr fun j => ?_⟩, tw⟩
  · by_cases c : j = i
    · subst c; rwa [self]
    · rw [other c]; exact k.1 j
  · by_cases c : j = i
    · subst c
      rw [self]
      have o := (g fun b => n (tw b)).moved (fun _ => l.rdy) (fun _ => l.seen) id fun _ _ q =>
        l.agree fits (fun b => n ⟨j, by rw [self]; exact b⟩) _ _ q
      exact ⟨o.trail, o.count, o.tasks, o.ended⟩
    · rw [other c]
      exact One.Good.tally ((k.2.resolve_left fun b => n (tw b)) j) L
theorem put (k : Inv H a s μ fits st) {p : J.Party} {tl : G.tallies.State} (l : Later (st.party i).books p.books) (f : Firm i p)
    (L : Lasts (X := runs H a s fits) st.tally tl)
    (g : ¬ Twice st → Holds H a s μ fits st.known tl i (st.party i).books (mem (st.party i).books p.notes))
    (e : p.notes.proved = (st.party i).notes.proved) (e' : p.notes.signed = (st.party i).notes.signed) :
    Ends H a s μ fits st { st.put i p with tally := tl } := ⟨(put_inv k l f L g).1, (put_inv k l f L g).2, fun j => by
  show (update st.party i p j).notes.proved = _ ∧ (update st.party i p j).notes.signed = _
  by_cases c : j = i
  · subst c; rw [update_self]; exact ⟨e, e'⟩
  · rw [update_of_ne c]; exact ⟨rfl, rfl⟩⟩
/-- A step on books and items alone. -/
theorem put_books (k : Inv H a s μ fits st) {n books mind} (l : Later (st.party i).books books) (f : Firm i ⟨n, books, mind, (st.party i).notes⟩) :
    Ends H a s μ fits st (st.put i ⟨n, books, mind, (st.party i).notes⟩) := put k l f .refl (fun b => k.2.resolve_left b i) rfl rfl
theorem less_trans {p p' p'' : Local Γ} (k : Less p p') (k' : Less p' p'') : Less p p'' := fun b e => k b (k' b e)
theorem keep (reqs) (p₀ : Local Γ) (y) (q : Soft y) (p) (k : Less p₀ p) : Leaves (fun r => Less p₀ r.2) (rules (J := J) H a s i reqs y p) :=
  leaves_mono (less_soft q reqs p) fun _ => less_trans k
/-- The state before an act of runs. -/
abbrev Before (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (μ : G.Streams) (fits : G.Fits) (st : J.State) (i : G.H) :=
  One.At (X := runs H a s fits) i (st.store a s (reads μ) i) (Rdy (st.party i).books) (Seen (st.party i).books)
    (i ∉ G.corrupt ∧ st.known ≠ none) (Twice st) (Less (st.party i).mind) st.tally
theorem before (k : Inv H a s μ fits st) : Before H a s μ fits st i (mem (st.party i).books (st.party i).notes) (st.party i).mind st.tally :=
  ⟨fun _ => id, .refl, k.2.imp_right (· i)⟩
theorem acts_ends (k : Inv H a s μ fits st) {x : G.Ask noRule} (hx : Leaves (fun r => Before H a s μ fits st i r.2.1 r.2.2.1 r.2.2.2)
    (Engine.front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (oracle (J := J)) (fun y => pure (H y)) (a, image a.2 s)
      (One.lone (X := runs H a s fits) oracle (rules H a s i ((st.party i).books.map (·.req))) i (st.store a s (reads μ) i)) (.inr x)
      (mem (st.party i).books (st.party i).notes, (st.party i).mind, st.tally))) :
    Leaves (fun r => Ends H a s μ fits st r.2) (acts H a s (reads μ) st i x) :=
  leaves_map hx fun _ c => put k .refl (fun b e => k.1 i b (c.1 b e)) c.2.1
    (fun n => let o := c.2.2.resolve_left n; ⟨o.trail, o.count, o.tasks, o.ended⟩) rfl rfl
theorem plain_ends (k : Inv H a s μ fits st) {y} (q : One.Plain (X := runs H a s fits) i y) :
    Leaves (fun r => Ends H a s μ fits st r.2) (acts H a s (reads μ) st i (.plain y)) :=
  acts_ends k ((before k).plain (keep _ _) _ q)
theorem rdy_set {books : List J.Book} {b c B'} (r : Rdy (books.set b B') c) : (c = b ∧ B'.out ≠ none) ∨ (c ≠ b ∧ Rdy books c) := by
  obtain ⟨B, o, e, f⟩ := r
  by_cases q : b = c
  · subst q
    rw [List.getElem?_set_self'] at e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact .inl ⟨rfl, by rw [show B'.out = some o from f]; nofun⟩
  · exact .inr ⟨Ne.symm q, B, o, by rwa [List.getElem?_set_ne q] at e, f⟩
theorem ends_ends (k : Inv H a s μ fits st) {b B} (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) (out) :
    Leaves (Ends H a s μ fits st) (ends H a s st i b B out) := by
  obtain ⟨hi, nr⟩ := k.1 i b w
  have soft (l : List (Robust.Ask Γ noRule)) (q : ∀ y ∈ l, Soft y) (p₀ p : Local Γ) (o : Less p₀ p) : Leaves (Less p₀)
      (l.foldlM (fun m x => Prod.snd <$> rules (J := J) H a s i ((st.party i).books.map (·.req)) x m) p) := by
    induction l generalizing p with
    | nil => exact o
    | cons y l ih =>
      rw [List.foldlM_cons]
      exact leaves_bind (leaves_map (keep _ p₀ y (q y List.mem_cons_self) p o) fun _ => id) fun p' =>
        ih (fun z hz => q z (List.mem_cons_of_mem _ hz)) p'
  unfold ends
  refine leaves_bind (P := fun m => Less (st.party i).mind m ∧ m.joined b ≠ some true) ?_ fun m d => ?_
  · rw [List.foldlM_cons]
    refine leaves_bind (leaves_map (P' := fun m => Less (st.party i).mind m ∧ m.joined b ≠ some true)
      (verdict_rule (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 e).1) _ hi) fun _ => id) fun m d => ?_
    refine leaves_mono (soft _ (fun y hy => ?_) m m fun _ => id) fun m' o => ⟨less_trans d.1 o, fun c => d.2 (o b c)⟩
    cases out with
    | none => cases hy
    | some o =>
      simp only [Option.elim, unused, List.mem_append, List.mem_map] at hy
      rcases hy with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> trivial
  · refine put_books k (later_set nr _) fun c q => ⟨hi, fun r => ?_⟩
    rcases rdy_set r with ⟨rfl, -⟩ | ⟨-, r⟩
    exacts [d.2 q, (k.1 i c (d.1 c q)).2 r]
theorem hears_out (B : J.Book) (e y) : (B.hears e y).out = B.out := by
  unfold Book.hears
  split <;> try rfl
  all_goals
    rcases J.X.parse B.x with _ | z
    · rfl
    · simp only [Option.bind_eq_bind, Option.bind_some]
      cases J.X.read z.prog (B.said.length + 1) e <;> rfl
theorem set_ends (k : Inv H a s μ fits st) {b B B'} (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B)
    (o : B'.out = B.out) : Ends H a s μ fits st (st.put i { st.party i with books := (st.party i).books.set b B' }) := by
  refine put_books k (later_set (k.1 i b w).2 _) fun c q => ⟨(k.1 i c q).1, fun r => ?_⟩
  rcases rdy_set r with ⟨rfl, n⟩ | ⟨-, r⟩
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (o ▸ n)
    exact (k.1 i c q).2 ⟨B, x, e, hx⟩
  · exact (k.1 i c q).2 r

set_option maxHeartbeats 800000 in
theorem host_ends (hid) (x : J.Calls) (q : ¬ Special x) (k : Inv H a s μ fits st) (fx : Fixed st) :
    Leaves (fun r => Ends H a s μ fits st r.2) (Setup.host H a s hid (reads μ) x st) := by
  have no : Ends H a s μ fits st st := .refl k
  have any {α β : Type} (p : J.Code α) (f : α → β) : Leaves (fun r => Ends H a s μ fits st r.2) ((fun y => (f y, st)) <$> p) :=
    leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) p) fun _ _ => no
  have book {i} {b : ℕ} {f : J.Book → J.Code (J.Answer × J.State)}
      (hf : ∀ B, (st.party i).books[b]? = some B → Leaves (fun r => Ends H a s μ fits st r.2) (f B)) :
      Leaves (fun r => Ends H a s μ fits st r.2) ((st.party i).books[b]?.elim (pure (.refused, st)) f) := by
    rcases e : (st.party i).books[b]? with _ | B
    exacts [no, hf B e]
  have shut {i} {b : ℕ} {B} (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) (out) (y : J.Answer) :
      Leaves (fun r => Ends H a s μ fits st r.2) ((y, ·) <$> ends H a s st i b B out) := leaves_map (ends_ends k w e out) fun _ => id
  rcases x with (z | z | z) | x
  · exact any _ id
  · exact any _ id
  · exact any _ id
  cases x with
  | account | answer => exact (q trivial).elim
  | fix table marks known key =>
    refine leaves_when (fun c => leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => ?_) fun _ => no
    exact ⟨⟨k.1, k.2.imp_right fun g j => (g j).moved (fun _ => id) (fun _ => id) (fun f => (f.2 c).elim) fun f => (f.2 c).elim⟩, id,
      fun _ => ⟨rfl, rfl⟩⟩
  | draw i =>
    refine leaves_then fun y => ?_
    split
    exacts [put_books k .refl (k.1 i), no]
  | start i x =>
    simp only [Setup.host]
    rcases J.request x (st.party i).books.length (byName (st.party i).books) with _ | r
    · exact no
    refine leaves_bind (join_rule _ _ _) fun y d => ?_
    split
    swap
    · exact no
    refine leaves_then fun z => ?_
    split
    swap
    · exact no
    obtain ⟨hi, e⟩ := d rfl
    refine put_books k (later_append _) fun c w => ⟨hi, fun ⟨B, o, h₁, h₂⟩ => ?_⟩
    by_cases l : c < (st.party i).books.length
    · rw [e, update_of_ne l.ne] at w
      exact (k.1 i c w).2 ⟨B, o, by rwa [List.getElem?_append_left l] at h₁, h₂⟩
    · rw [List.getElem?_append_right (not_lt.1 l)] at h₁
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h₁)
      cases h₂
  | root i b g =>
    refine leaves_when (fun w => book fun B e => leaves_then fun y => ?_) fun _ => no
    beta_reduce
    split
    exacts [shut w e _ _, set_ends k w e rfl]
  | list i b l =>
    refine leaves_when (fun w => book fun B e => leaves_then fun y => ?_) fun _ => no
    beta_reduce
    split
    exacts [shut w e _ _, set_ends k w e rfl]
  | round i b t =>
    refine leaves_when (fun w => book fun B e => leaves_then fun y => ?_) fun _ => no
    beta_reduce
    split
    exacts [shut w e _ _, set_ends k w e (hears_out ..)]
  | ready i b pre =>
    refine leaves_when (fun w => book fun B e => leaves_then fun y => ?_) fun _ => no
    split
    swap
    · exact no
    refine leaves_then fun z => ?_
    split
    exacts [shut w e _ _, no]
  | opens i b =>
    refine book fun B e => leaves_then fun y => ?_
    split
    swap
    · exact no
    exact leaves_map (leaves_when (fun w => ends_ends k w e _) fun _ => no) fun _ => id
  | pads i b r => exact book fun _ _ => any _ _
  | entry i b => exact book fun _ _ => any _ _
  | fail i b => exact leaves_when (fun w => book fun B e => shut w e _ _) fun _ => no
  | approve i msg => exact plain_ends k trivial
  | run i r =>
    simp only [Setup.host]
    rcases e : own (st.party i).books r with _ | x
    · exact no
    refine leaves_when (fun ad => acts_ends k ((before k).starts (keep _ _) _ _ _ (leaves_mono (start_rule _ _ _) fun z d o _ => ?_))) fun _ => no
    obtain ⟨hi, ne, nd, gs⟩ := d o
    have nm := names_first (H := H) (a := a) (s := s) fits e ad gs (st.party i).notes
    refine ⟨⟨hi, fx i fun c => ?_⟩, nd, nm⟩
    obtain ⟨B, -, h₁, -⟩ := (nm (Classical.arbitrary _) 0 (List.length_pos_of_ne_nil ne)).1 _ List.mem_cons_self
    rw [c] at h₁
    cases h₁
  | audit i l =>
    simp only [Setup.host]
    rcases List.mapM (m := Option) (item (st.party i).books) l with _ | l'
    · exact no
    exact acts_ends k ((before k).audits (keep _ _) _ _ fun _ => audit_rule _ _ _)
  | reply i au n e root list => exact acts_ends k ((before k).reply (keep _ _) _ _ _ _ _ _)
  | closeRun i n => exact plain_ends k rfl
  | closeAttempt i x =>
    simp only [Setup.host]
    rcases item (st.party i).books x with _ | y
    exacts [no, plain_ends k trivial]
  | drop i c x =>
    simp only [Setup.host]
    rcases item (st.party i).books x with _ | y
    exacts [no, plain_ends k trivial]
  | restart i => exact plain_ends k rfl
end Trail
open Trail

variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (μ : G.Streams)
theorem trails (fits : G.Fits) : Trails J H a s μ fits := by
  refine ⟨Inv H a s μ fits, ⟨fun _ _ => nofun, .inr fun _ => ⟨nofun, nofun, fun _ _ _ e => by simp [mem, Setup.State.start, Notes.start] at e,
    nofun⟩⟩, fun hid x st q k fx => host_ends hid x q k fx, fun st j p d => ⟨fun k => (put_inv (tl := st.tally)
      (p := { st.party j with notes := { (st.party j).notes with proved := p, signed := d } }) k .refl (k.1 j) .refl
      fun n => let o := k.2.resolve_left n j; ⟨o.trail, o.count, o.tasks, o.ended⟩).1, exists_congr fun i => ?_⟩, fun st k n i y hy => ?_⟩
  · have : ((noted st j p d).party i).books = (st.party i).books := by
      show (update st.party j _ i).books = _
      by_cases c : i = j
      · subst c; rw [update_self]
      · rw [update_of_ne c]
    rw [this]
  · obtain ⟨f, g, -, c⟩ := (k.2.resolve_left n i).trail y hy
    exact ⟨f.1, f.2, g, c⟩
end ExactSeeds.Robust.Join.Proof.Acc
