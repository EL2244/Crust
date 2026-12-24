import MoulinTables.Proof.Two.Engine.Layer.Moves

/-! # The moves on keys and those of the common program, as distributions -/
noncomputable section
namespace MoulinTables.Two.Run.Keying
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
open Late (law_each law_look)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {ν : Shares → PMF Pair}
variable {α β σ : Type} (a : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)) (κ : (F.setting C C').KeyName → L.Secret) (g : (z : A L) → AV L z)
variable (N : ℕ) (key : Key) (s : F.Home) (k : L.Rings) (D : Set p.Party) (u : σ)

theorem ports_eq : L.ports = behind (fun y => L.lift y) L.ports.pass := rfl
/-- One move on keys. -/
abbrev onKeys (x : F.Turn C C' L.Post) : PMF ((Reply L x × F.Home × L.Rings) × Set p.Party × σ) := lawWith (H₁ (sh a κ) g) (L.turn N key 0 x (s, k)) (D, u)
theorem turn_hash (z) : onKeys a κ g N key s k D u (.hash z) = .pure ((gT g (.hash z), s, k), D, u) := by
  simp only [onKeys, Layers.turn, Frame.turn, lawWith_map, law_look (H := H₁ (sh a κ) g) (T := gT g) fun _ _ => rfl, PMF.pure_map]
theorem turn_key (named ring gram) : onKeys a κ g N key s k D u (.key named ring gram) =
    if s.desk.book.keyed then .pure ((s.desk.book.key, s, k), D, u) else
      (if (pub key).isSome then (lawWith a (stores key (ring (pub key)) (gram (pub key))) u).map (·.2) else .pure u).map fun u =>
        ((pub key, keyed C' key s named, k), D, u) := by
  simp only [onKeys, Layers.turn, lawWith_map]
  rw [ports_eq, law_key a κ N key _ _ (law_port _ g)]
  by_cases e : s.desk.book.keyed
  · rw [if_pos e, if_pos e, PMF.pure_map]
  · rw [if_neg e, if_neg e, PMF.map_comp]; rfl
theorem turn_draw (j) : onKeys a κ g N key s k D u (.draw j) = if s.desk.book.key = none then .pure ((none, s, k), D, u) else
    (a (.inl (.inr (.draw j (V.beside j)))) u).bind fun r => if Option.isSome r.1 ∧ k j = none then
      (lawWith a (reads L j) r.2).map fun q => ((r.1, drew s j r.1, update k j (some (fill κ j q.1))), insert j D, q.2)
    else .pure ((r.1, drew s j r.1, k), if Option.isSome r.1 then insert j D else D, r.2) := by
  simp only [onKeys, Layers.turn]
  rw [lawWith_seq, ports_eq, law_draw a κ N key _ _ (law_port _ g)]
  split_ifs
  · rw [PMF.pure_bind]; exact congrArg (lawWith _ · _) (if_neg (by simp))
  · rw [PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    simp only [comp_apply]
    split_ifs with c d d
    · have e : (each p.N fun l => port (L.lift (V.top (.stream j (Layers.pair j l) L.label))) : F.Code L.Call L.Ans _) = port (L.lift (reads L j)) := by
        simp only [port, Layers.lift, reads, via_each]
      rw [e, lawWith_seq, law_port, law_reads a κ (Set.mem_insert ..), PMF.bind_map]; rfl
    · exact (d c.1).elim
    · rfl
    · rfl
theorem turn_start (j x) : onKeys a κ g N key s k D u (.start j x) =
    if s.fixed ∧ s.desk.book.key ≠ none then (a (.inl (.inr (.run (.start j x ())))) u).map fun r => ((r.1, began s j r.1 x, k), D, r.2)
    else .pure ((none, s, k), D, u) := by
  simp only [onKeys, Layers.turn, lawWith_map]
  rw [ports_eq, law_start a κ N key _ _ (law_port _ g)]
  split_ifs; exacts [PMF.map_comp .., PMF.pure_map ..]
theorem turn_collect (j n ρ) : onKeys a κ g N key s k D u (.collect j n ρ) =
    (s.runs j n).elim (.pure ((False, s, k), D, u)) fun r => (a (.inl (.inr (.run (.result j n)))) u).map fun o =>
      (Option.elim (if ↑(S p C) ⊆ D then o.1 else none) (False, s, k) fun out => (True, took N s j r out ρ, k), D, o.2) := by
  simp only [onKeys, Layers.turn, lawWith_map]
  rw [ports_eq, law_collect a κ N key _ _ (law_port _ g)]
  cases s.runs j n
  · exact PMF.pure_map ..
  · refine (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun o => ?_))
    simp only [comp_apply]
    generalize (if ↑(S p C) ⊆ D then o.1 else none) = y
    cases y <;> rfl
theorem turn_show (j n i b) : onKeys a κ g N key s k D u (.show j n i b) = .pure (((showed C N s j n i b).1, (showed C N s j n i b).2, k), D, u) := rfl
theorem turn_post {z : V.Post} (h : L.Allows (.engine (.inl z))) : onKeys a κ g N key s k D u (.engine (.inl z)) =
    (a z.call u).map fun r => ((r.1, s, k), D, r.2) := by
  simp only [onKeys, Layers.turn, Frame.turn, lawWith_map]
  refine (congrArg (fun x => PMF.map _ (PMF.map _ x)) ((law_port _ g (call z.call) _).trans ((lawWith_call ..).trans (sh_post a κ h D u)))).trans ?_
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem turn_ask (z : L.Ask) : onKeys a κ g N key s k D u (.engine (.inr z)) = .pure ((gA g z, s, k), D, u) := by
  simp only [onKeys, Layers.turn, Frame.turn, lawWith_map]
  refine (congrArg (fun x => PMF.map _ (PMF.map _ x)) (law_ask _ g z _)).trans ?_
  rw [PMF.pure_map, PMF.pure_map]
/-- A Commit with the noise and draws `y`, the values `ρ` and the pads. -/
def commitV (j : p.Party) (n : Name) (ρ : Pairs F.R) (pads : p.Party → (Label.commit n).Msg F.R) (y : Pair × Wire.Own F.R) : Option (Message F.R) × F.Home :=
  let t : Aside F.R := fun i => (ρ i, y.2)
  (some ⟨.commit n, sendV g (s.mine j) j [] t key.1.2 y.1 (.commit n) pads⟩, committed s j n ((s.mine j).bunch ∅ j t n))
/-- The draw from fresh bytes. -/
def drawn' (n : Name) (j : p.Party) (v : Shares) : PMF (Pair × Wire.Own F.R) := (unif L.Fresh).map fun x =>
  (L.noise (gA g (.stream (L.short (gA g (.seed x j n))))) v, L.draws (gA g (.seed x j n)))
theorem turn_commit (j n) : onKeys a κ g N key s k D u (.commit j n) = if Commits N s j n then
    (drawn' g n j ((s.mine j).shares j n)).map fun y =>
      let r := commitV g key s j n (spread j (fun l => partV g (k.at j l) n j l) fun i => partV g (k.at j i) n i j) (fun i => padV g (k.at j i) j _ i) y
      ((r.1, r.2, k), D, u)
    else .pure ((none, s, k), D, u) := by
  simp only [onKeys, Layers.turn]
  by_cases c : Commits N s j n
  · rw [if_pos c, if_pos (show _ ∧ _ from c), lawWith_sample_seq, drawn', PMF.map_comp]
    refine congrArg _ (funext fun x => ?_)
    rw [lawWith_seq, law_ask, PMF.pure_bind, lawWith_seq, law_ask, PMF.pure_bind, lawWith_seq, law_parts g _ (law_ask _ g · _), PMF.pure_bind,
      lawWith_seq, law_send, PMF.pure_bind]; rfl
  · rw [if_neg c, if_neg (show ¬ (_ ∧ _) from c)]; rfl
/-- A call after Commit, with the pads of each sender and label. -/
def lateV (x : Two.Call p) (msg : (j : p.Party) → List MoulinCores.Chal → (l : Label p) → l.Msg F.R × Bare F.R) :
    PMF ((x.Reply × Option (Message F.R)) × F.Home) :=
  if Late x ∧ s.desk.Admits x then (lawWith (near key g) (Book.step C C'.1 N x s.desk.book) { shifts := s.shifts }).bind fun r =>
    match sends r.1.2 x r.1.1 with
    | some (j, l) => (lawWith (near key g) (Desk.picks { s.desk with book := r.1.2 } l) r.2).map fun c => ((r.1.1, some ⟨l, msg j c.1 l⟩), later s r.1.2 c.2)
    | none => .pure ((r.1.1, none), later s r.1.2 r.2)
  else .pure ((x.refuse, none), s)
theorem turn_late (x) : onKeys a κ g N key s k D u (.late x) = (lateV g N key s x fun j c l =>
    sendV g (s.mine j) j c 0 key.1.2 0 l fun i => padV g (k.at j i) j l i).map fun r => ((r.1, r.2, k), D, u) := by
  simp only [onKeys, Layers.turn, lateV]
  split_ifs with c
  · rw [lawWith_seq, law_beside key g fun _ _ => rfl, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [comp_apply, note_eq c.1]
    rcases sends r.1.2 x r.1.1 with _ | ⟨j, l⟩
    · simp only [PMF.pure_map]; rfl
    · simp only []
      rw [lawWith_seq, law_beside key g fun _ _ => rfl, PMF.bind_map, PMF.map_comp]
      refine congrArg _ (funext fun y => ?_)
      rw [comp_apply, lawWith_map, law_send, PMF.pure_map]; rfl
  · simp only [PMF.pure_map]; rfl

variable (ω : Wants L ν)
/-- One move of the common program. -/
abbrev common (x : F.Turn C C' L.Post) : PMF ((Reply L x × F.Home × L.Rings) × Set p.Party × σ) :=
  lawWith (HD (sh a κ) g ω) (stepD L ν N key x (s, k)) (D, u)
theorem common_commit (j n) : common a κ g N key s k D u ω (.commit j n) = if Commits N s j n then
    (ω.draw n j ((s.mine j).shares j n)).map fun y =>
      let r := commitV g key s j n (spread j (fun l => partW g ω (k.at j l) n j l) fun i => partW g ω (k.at j i) n i j) (padW g ω (k.at j) j _) y
      ((r.1, r.2, k), D, u)
    else .pure ((none, s, k), D, u) := by
  simp only [common, stepD]
  split_ifs
  · rw [want, lawWith_call_seq, HD, PMF.bind_map]
    refine congrArg _ (funext fun y => ?_)
    rw [comp_apply, lawWith_seq, law_partsD, PMF.pure_bind, lawWith_map, law_sendD, PMF.pure_map]; rfl
  · rfl
theorem common_late (x) : common a κ g N key s k D u ω (.late x) = (lateV g N key s x fun j c l =>
    sendV g (s.mine j) j c 0 key.1.2 0 l (padW g ω (k.at j) j l)).map fun r => ((r.1, r.2, k), D, u) := by
  simp only [common, stepD, lateV]
  split_ifs with c
  · rw [lawWith_seq, law_up, law_beside key g fun _ _ => rfl, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [comp_apply]
    rcases sends r.1.2 x r.1.1 with _ | ⟨j, l⟩
    · simp only [PMF.pure_map]; rfl
    · simp only []
      rw [lawWith_seq, law_up, law_beside key g fun _ _ => rfl, PMF.bind_map, PMF.map_comp]
      refine congrArg _ (funext fun y => ?_)
      rw [comp_apply, lawWith_map, law_sendD, PMF.pure_map]; rfl
  · simp only [PMF.pure_map]; rfl
theorem common_eq {x : F.Turn C C' L.Post} (h : match x with | .commit .. | .late _ => False | _ => True) :
    common a κ g N key s k D u ω x = onKeys a κ g N key s k D u x := by
  cases x <;> first | exact h.elim | exact law_up ..

/-! ## The invariant -/
/-- A busy party is an honest preparer, and all these have drawn. Who has drawn has read its keys. -/
def Inv : Prop := (∀ j, Busy s.desk.book j → j ∈ S p C ∧ ↑(S p C) ⊆ D) ∧ ∀ j ∈ D, k j ≠ none
variable {s k D}
theorem Inv.fades (h : Inv s k D) {s' : F.Home} (f : ∀ j, Busy s'.desk.book j → Busy s.desk.book j) : Inv s' k D := ⟨fun j b => h.1 j (f j b), h.2⟩
theorem Inv.grow (h : Inv s k D) {j : p.Party} {k' : L.Rings} (e : k' j ≠ none) (e' : ∀ l, k l ≠ none → k' l ≠ none) : Inv s k' (insert j D) :=
  ⟨fun l b => ⟨(h.1 l b).1, (h.1 l b).2.trans (Set.subset_insert ..)⟩, fun l m => m.elim (fun d => d ▸ e) fun m => e' l (h.2 l m)⟩
theorem Inv.reads (h : Inv s k D) {j} (b : Busy s.desk.book j) : j ∉ C ∧ ∃ r, k j = some r :=
  ⟨(mem_sdiff.1 (h.1 j b).1).2, Option.ne_none_iff_exists'.1 (h.2 j ((h.1 j b).2 (mem_coe.2 (h.1 j b).1)))⟩
theorem busy_drew (j y l) : Busy (drew s j y).desk.book l → Busy s.desk.book l := by unfold drew; split_ifs <;> exact id
theorem book_began (j b x) : (began s j b x).desk.book = s.desk.book := by unfold began; split <;> rfl
theorem Inv.took (h : Inv s k D) (e : ↑(S p C) ⊆ D) (j r) (out : (F.setting C C').Result) (ρ) :
    Inv (Keying.took (C := C) (C' := C') N s j r out ρ) k D := by
  refine ⟨fun l b => ⟨?_, e⟩, h.2⟩
  have := holds (C := C) (D := C'.1) (N := N) j (r.2.items r.1) s.desk.book
  rcases b with ⟨y, b⟩ | ⟨n, b⟩
  · exact (this.2 l y b).elim (fun m => (h.1 l (.inl ⟨y, m⟩)).1) fun m => m.1 ▸ m.2.1
  · exact (h.1 l (.inr ⟨n, this.1 ▸ b⟩)).1
theorem fades_showed (j n i b) : Fades s.desk.book (showed C N s j n i b).2.desk.book := by
  unfold showed; split_ifs; exacts [fades_still .., ⟨fun _ h => h, fun _ _ h => h⟩]
theorem marks_counted (B : Book p) (n) : (counted B n).mark = B.mark ∧ (counted B n).lists = B.lists := by unfold counted; split_ifs <;> exact ⟨rfl, rfl⟩
theorem busy_committed (j n b l) : Busy (committed s j n b).desk.book l → Busy s.desk.book l := by
  simp only [Busy, committed, (marks_counted _ _).1, (marks_counted _ _).2, imp_self]
theorem Commits.busy {j n} (h : Commits N s j n) : s.desk.book.mark j (.attempt n) ≠ none := by rw [h.1.1]; simp
/-- Two ways to form the messages that agree at busy senders. -/
theorem late_coupled {s' : F.Home} (x) (e : s'.desk = s.desk ∧ s'.shifts = s.shifts) {msg msg'} {φ : Option (Message F.R) → Option (Message F.R)} (φ₀ : φ none = none)
    (h : ∀ j c l, Busy s.desk.book j → Layers.sender x = some j → (∀ n, l ≠ .commit n) → φ (some ⟨l, msg' j c l⟩) = some ⟨l, msg j c l⟩) :
    Coupled (fun r r' => r.1 = (r'.1.1, φ r'.1.2) ∧ (r.2 = s ∧ r'.2 = s' ∨ ∃ B W, Fades s.desk.book B ∧ r.2 = later s B W ∧ r'.2 = later s' B W)) 1 0
      (lateV (C := C) (C' := C') g N key s x msg) (lateV (C := C) (C' := C') g N key s' x msg') := by
  simp only [lateV, e.1, e.2]
  split_ifs with c
  · refine MoulinCores.coupled_binds _ fun r hr => ?_
    have f := lawWith_leaves (fades_step (C := C) (D := C'.1) (N := N) (.inl c.1) s.desk.book) _ r hr
    rcases d : sends r.1.2 x r.1.1 with _ | ⟨j, l⟩
    · exact Coupled.pure ⟨by rw [φ₀], .inr ⟨_, _, f.1, rfl, rfl⟩⟩
    · have b := sends_busy f.1 f.2 d
      exact MoulinCores.coupled_maps _ fun y _ => ⟨by rw [h j _ l b.1 b.2.1 b.2.2], .inr ⟨_, _, f.1, rfl, rfl⟩⟩
  · exact Coupled.pure ⟨by rw [φ₀], .inl ⟨rfl, rfl⟩⟩

end MoulinTables.Two.Run.Keying
