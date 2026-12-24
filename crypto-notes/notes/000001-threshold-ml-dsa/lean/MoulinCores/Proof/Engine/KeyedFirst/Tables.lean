import MoulinCores.Proof.Engine.KeyedFirst.TablesSends
import MoulinCores.Proof.Engine.KeyedFirst.Right
import MoulinCores.Proof.Engine.Keyed.Rows

/-! # First kind on keys: from tables by digest and name to tables by label and batch -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled
open MoulinCores.Wire (Rings Tested)
open MoulinCores.Wire.First (Label Lot Twin Tag Named Hidden Table With look cover joined tagOf tagKey testing)
open Frame.Supply (Port Post moves quiet)
open Run.Keyed (Below passed starPr)
open Run.Stack (keysOf)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts)
open SeedEngine.Keyed.Proof (Ends.triv Ends.seq Ends.map Ends.via)
open First.Swap (hosting barePorts)
open scoped ENNReal
variable {panel X L opens Z w ν N} {key : Key} {u u' : St Z} {log log' : List (Title F.rings F.Dg)} {f : Below X}

theorem Stays.of (e₁ : u'.1.base = u.1.base) (e₂ : u'.1.helped = u.1.helped) (e₃ : u'.1.more.named = u.1.more.named) (e₄ : u'.2.1 = u.2.1)
    (e₅ : u'.2.2.toTrack = u.2.2.toTrack) (e₆ : u'.2.2.keyed = u.2.2.keyed) : Stays Z u u' :=
  ⟨e₁ ▸ fun _ _ _ => id, e₂ ▸ fun _ _ _ => id, e₆.ge, fun _ => by rw [e₄], e₅ ▸ fun _ _ => id, e₅ ▸ fun _ _ => id, fun _ => by rw [e₅],
    fun _ _ => by unfold Keyed.pooled; rw [e₁]; exact id, e₃ ▸ fun _ _ => id, e₁ ▸ fun _ _ => id⟩
theorem Joins.stays {s t} (h : Joins L u.1 u.2.2 log f s t) (k : Stays Z u u') (m : log ⊆ log') : Joins L u'.1 u'.2.2 log' f s t :=
  ⟨h.near, h.below, h.rows.mono fun _ _ a => ⟨a.stays k m, fun _ => rfl⟩, h.parts.mono (PartLink.stays k)⟩
theorem Facts.kept {s : First.Home F C C'} {t : Notes F C C'} {j l m y} (h : Facts X (keep s j l m) (t.sent j l y)) : Facts X s t := by
  cases l <;> exact ⟨h.agree, h.apart, h.names, h.marked⟩
theorem serve_zero {Q Q' σ : Type} {A : Q → Type} {A' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {h : (c : Q) → σ → Prog Q' A' (A c × σ)}
    (hh : ∀ c s, o c = false → (h c s).Calls o' 0) {x : Prog Q A α} (hx : x.Calls o 0) (s : σ) : (x.serve h s).Calls o' 0 := by
  induction x generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hx b) s
  | ask c k ih => exact Calls.bind_le (hh c s (by simpa using hx.1)) (fun r => ih r.1 (by simpa using hx.2 r.1) r.2) le_rfl
theorem via_zero {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {o' : Q' → Bool} {g : (c : Q) → Prog Q' A' (A c)} (hg : ∀ c, (g c).Calls o' 0)
    (x : Prog Q A α) : (x.via g).Calls o' 0 := (Calls.via (o := fun _ => false) (k := 0) (fun c => (hg c).mono (Nat.zero_le _)) (Calls.none x 0)).mono le_rfl
/-- The moves that send a message or a deposit. -/
def sending : Bytes ⊕ Turn F (F.setting C C').Adv → Bool | .inr (.late ..) | .inr (.deposit ..) | .inr (.answer ..) => true | _ => false
theorem hosting_quiet (c s) (h : sending c = false) : (hosting panel N ν (barePorts F C C') key c s).Calls secret 0 := by
  have port' {β : Type} (x : Prog (F.setting C C').Both (Both.Ans _) β) : (port (F := F) x).Calls secret 0 :=
    via_zero (o' := secret) (g := fun z => outer (.inl z)) (fun _ => Calls.call_zero rfl 0) x
  have com (x s) : (First.common N ν (barePorts F C C') key x s).Calls secret 0 := Calls.map (via_zero (by
    rintro (z | z)
    exacts [Calls.call_zero rfl 0, Calls.sample _ 0]) _)
  rcases c with z | z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | _ | _ | _ | z <;> try cases h
  · exact (Calls.call_zero rfl 0).map
  · exact (Calls.call_zero rfl 0).map
  · have all {ι : Type} (l : List ι) (g : ι → First.Code F (F.setting C C').Both (Both.Ans _) Unit) (hg : ∀ i, (g i).Calls secret 0) :
        (l.forM g).Calls secret 0 := by
      induction l with
      | nil => trivial
      | cons a l ih => exact Calls.bind_le (hg a) (fun _ => ih) le_rfl
    exact Calls.ite trivial (Calls.bind_le (b := 0) (Calls.call_zero rfl 0) (fun T => Calls.bind_le (b := 0) (com _ _) (fun r => Calls.ite
      (Calls.bind_le (b := 0) (all _ _ fun _ => port' _) (fun _ => Calls.bind_le (b := 0) (all _ _ fun _ => port' _) (fun _ => trivial) le_rfl) le_rfl)
      trivial) le_rfl) le_rfl)
  · exact com _ _
  · exact Calls.ite (com _ _).map trivial
  · simp only [hosting, First.turn]
    split
    · refine Calls.bind_le (b := 0) (port' _) (fun r => ?_) le_rfl
      split <;> trivial
    · exact (com _ _).map
  · exact com _ _
  · exact com _ _
theorem common_quiet (c) (h : Plain c ∨ ∃ j m x, c = .inr (.inl (.collect j m x))) (u) :
    (common (RB := RB) panel X L opens Z w ν N key c u).Calls secret 0 := by
  refine Calls.map (serve_zero hosting_quiet ?_ _)
  have deep {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s) : (down X opens Z w x s).Calls sending 0 :=
    Calls.map (serve_zero (o := fun _ => false) (fun c _ _ => Calls.map (by
      rcases c with (_ | _ | _ | _ | _ | _) | _ <;> first | exact Calls.call_zero rfl 0 | trivial)) (Calls.none _ 0) _)
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp only [relay]
  case inr.inl.draw => exact deep _ _
  case inr.inl.start => exact (deep _ _).map
  case inr.inl.engine => exact deep _ _
  case inr.inr => exact (deep _ _).map
  case inr.inl.late => rcases h with h | ⟨_, _, _, h⟩ <;> cases h
  case inr.inl.deposit => rcases h with h | ⟨_, _, _, h⟩ <;> cases h
  case inr.inl.answer => rcases h with h | ⟨_, _, _, h⟩ <;> cases h
  all_goals exact (Calls.call_zero rfl 0).map
theorem host_plain {Q : Type} {A : Q → Type} (W : Way Z Q A) {c} (h : Plain c) (v) : hostBy (RB := RB) panel X L opens Z w ν N key W c v =
    (fun r => (r.1, r.2, v.2)) <$> lifted W.emb (common panel X L opens Z w ν N key c v.1) := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | exact h.elim
theorem late_log {Q : Type} {A : Q → Type} (W : Way Z Q A) (x reply v) : Leaves (fun r => v.2.2 ⊆ r.2.2.2) (lateBy panel L Z w N key W x reply v) := by
  unfold lateBy
  refine iteInduction (motive := Leaves _) (fun _ => Ends.seq _ fun r => ?_) fun _ _ => id
  dsimp only
  split
  exacts [Ends.seq _ fun _ => List.subset_cons_self .., Ends.seq _ fun _ _ => id, fun _ => id]
theorem collect_log {Q : Type} {A : Q → Type} (W : Way Z Q A) (j m v) :
    Leaves (fun r => v.2.2 ⊆ r.2.2.2) (collectBy (RB := RB) panel X L opens Z w ν N key W j m v) := by
  unfold collectBy
  exact Ends.seq _ fun r => iteInduction (motive := Leaves _) (fun _ => Ends.seq _ fun _ => List.Subset.refl _) fun _ => List.Subset.refl _
theorem deposit_log {Q : Type} {A : Q → Type} (W : Way Z Q A) (j y v) : Leaves (fun r => v.2.2 ⊆ r.2.2.2) (depositBy panel X L Z w key W j y v) := by
  unfold depositBy
  split
  exacts [Ends.map _ fun _ => List.Subset.refl _, List.Subset.refl _]
theorem answer_log {Q : Type} {A : Q → Type} (W : Way Z Q A) (a j e v) : Leaves (fun r => v.2.2 ⊆ r.2.2.2) (answerBy panel L Z w key W a j e v) := by
  simp only [answerBy]
  split
  · split
    exacts [List.Subset.refl _, Ends.map _ fun _ => List.subset_cons_self ..]
  · exact List.Subset.refl _
theorem plain_log {Q : Type} {A : Q → Type} (W : Way Z Q A) {c} (h : Plain c) (v) :
    Leaves (fun r => v.2.2 ⊆ r.2.2.2) (hostBy (RB := RB) panel X L opens Z w ν N key W c v) := by
  rw [host_plain W h]
  generalize lifted W.emb _ = y
  exact Ends.map y fun _ => List.Subset.refl v.2.2
theorem host_log {Q : Type} {A : Q → Type} (W : Way Z Q A) (c v) :
    Leaves (fun r => v.2.2 ⊆ r.2.2.2) (hostBy (RB := RB) panel X L opens Z w ν N key W c v) := by
  have (c : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party) : Plain c ∨ (∃ j m x, c = .inr (.inl (.collect j m x))) ∨ (∃ x y, c = .inr (.inl (.late x y))) ∨
      (∃ j y x, c = .inr (.inl (.deposit j y x))) ∨ ∃ a j e, c = .inr (.inl (.answer a j e)) := by
    rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [Plain]
  rcases this c with h | ⟨j, m, x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨j, y, x, rfl⟩ | ⟨a, j, e, rfl⟩
  exacts [plain_log W h v, collect_log W j m v, late_log W x y v, deposit_log W j y v, answer_log W a j e v]
theorem Clash.mono (m : log ⊆ log') : Clash L log → Clash L log' := fun ⟨t, a, t', b, c⟩ => ⟨t, m a, t', m b, c⟩

variable (L) in
/-- Equal memories, the invariant, and joined tables. -/
def Pace (Inv : St Z → Below X → Prop) (a : Full Z × Left X) (b : Full Z × Right X) : Prop :=
  a.1 = b.1 ∧ Inv a.1.1 b.2.2.2 ∧ Joins L a.1.1.1 a.1.1.2.2 a.1.2.2 b.2.2.2 a.2 b.2
/-- **One move keeps the two games in step, unless two titles meet.** -/
theorem coupled_host {Inv} (k : Kept (RB := RB) panel X L opens Z w ν N key Inv) (slots : Slotted F.rings) (c a b) (h : Pace L Inv a b) :
    Coupled (fun a b => Clash L a.2.1.2.2 ∨ a.1 = b.1 ∧ Pace L Inv a.2 b.2) 1 0
      (Common.under (leftH X) (hostBy (RB := RB) panel X L opens Z w ν N key (wayT panel X L Z w)) c a)
      (Common.under (rightH X) (hostBy panel X L opens Z w ν N key (wayI panel X Z)) c b) := by
  obtain ⟨⟨u, pool, log⟩, s⟩ := a
  obtain ⟨_, t⟩ := b
  obtain ⟨rfl, inv, j₀⟩ := h
  dsimp only at inv j₀
  refine Coupled.map ?_
  by_cases clash : Clash L log
  · exact coupled_all _ fun y hy _ => .inl (clash.mono (lawWith_leaves (host_log _ c _) _ y hy))
  have code {β : Type} {Φ : β → Below X → Prop} (y : Above X β) (hy : y.Calls secret 0) (q : Walk X Φ y t.2.2) :
      Coupled (fun a b => a.1 = b.1 ∧ Φ a.1 b.2.2.2 ∧ Joins L u.1 u.2.2 log b.2.2.2 a.2 b.2) 1 0
        (lawWith (leftH X) (lifted tallCall y) s) (lawWith (rightH X) (lifted call y) t) := by
    rw [lifted_call]
    exact (coupled_code y hy j₀.near q).mono (fun a b e => ⟨e.1, e.1 ▸ e.2.2.2, j₀.still e.2.1 e.2.2.1 rfl⟩) le_rfl le_rfl
  by_cases h : Plain c
  · rw [host_plain _ h, host_plain _ h, lawWith_map, lawWith_map]
    refine Coupled.map ((code _ (common_quiet c (.inl h) u) (k.plain c u _ h inv)).mono ?_ le_rfl le_rfl)
    rintro ⟨r, s'⟩ ⟨_, t'⟩ ⟨rfl, q, e⟩
    exact .inr ⟨rfl, rfl, q.1, e.stays q.2.1 fun _ => id⟩
  rcases c with _ | (_ | _ | _ | _ | ⟨j, m, x⟩ | _ | ⟨x, reply⟩ | ⟨j, y, x⟩ | ⟨a, j, e⟩ | _) | _ <;> try exact absurd trivial h
  · simp only [hostBy, collectBy, lawWith_seq]
    refine coupled_seq (code _ (common_quiet _ (.inr ⟨_, _, _, rfl⟩) u) (k.collect j m u _ inv)) ?_
    rintro ⟨r, s'⟩ ⟨_, t'⟩ ⟨rfl, ⟨q₀, q, q', -⟩, e⟩
    dsimp only at q₀ q q' e ⊢
    split <;> exact .pure (.inr ⟨rfl, rfl, q₀ ▸ q, e.stays q' fun _ => id⟩)
  · simp only [hostBy, lateBy]
    split
    swap
    · exact .pure (.inr ⟨rfl, rfl, inv, j₀⟩)
    rename_i g
    rw [lawWith_seq, lawWith_seq]
    let y : Above X _ := ((Book.step C N x u.1.base.desk.book).via (R' := fun _ : Bytes => Out) fun | .inl z => call z | .inr z => pure z.refuse).via
      fun z => outer (.inr z)
    refine coupled_seq ((code y (via_zero (fun _ => Calls.call_zero rfl 0) _) (walk_leaves (via_zero (fun _ => Calls.call_zero rfl 0) _)
      (Ends.via (k.late x u _ g.1 g.2.1 g.2.2 inv) _) _)).of_eqs (congrArg (lawWith _ · _) ?_) (congrArg (lawWith _ · _) ?_)) ?_
    · simp only [y, lifted, via_via]; congr; funext c; rcases c with _ | _ <;> rfl
    · simp only [y, lifted, via_via]; congr; funext c; rcases c with _ | _ <;> rfl
    rintro ⟨r, s₁⟩ ⟨_, t₁⟩ ⟨rfl, ⟨⟨st, due, idle⟩, e⟩, j₁⟩
    dsimp only at st due idle e j₁ ⊢
    rw [← e] at due idle
    have more : (booked x u.1 r).1.more = u.1.more := rfl
    generalize booked x u.1 r = b at *
    obtain ⟨s', _ | ⟨⟨j, l⟩, req⟩⟩ := b
    · have st' (ch) : Stays Z u ({ s' with more := { u.1.more with checked := ch } }, u.2) := { st with marked := fun _ _ => id }
      rcases testing r.2 x r.1 with _ | ⟨a, j, v⟩
      · refine .pure (.inr ⟨rfl, rfl, ?_, j₁.stays st fun _ => id⟩)
        have := idle rfl u.1.more.checked
        rwa [← more] at this
      · dsimp only
        rw [lawWith_seq, lawWith_seq]
        refine coupled_seq (along_tags _ _ j₁) ?_
        rintro ⟨T, s₂⟩ ⟨_, t₂⟩ ⟨rfl, j₂⟩
        exact .pure (.inr ⟨rfl, rfl, j₂.below ▸ idle rfl _, j₂.below ▸ j₂.stays (st' _) fun _ => id⟩)
    obtain ⟨d, i⟩ := due j l req rfl
    dsimp only
    rw [lawWith_seq, lawWith_seq]
    by_cases clash : Clash L (title (digests s' j) l :: log)
    · exact coupled_all _ fun y hy _ => .inl (by
        obtain ⟨_, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
        cases mem_lawWith_pure.1 hy
        exact clash)
    refine coupled_seq (along_send (u := ((s', u.2), pool, log)) (Facts.kept (k.facts _ _ _ _ _ _ _ _ (i 0 0))) slots clash key d List.mem_cons_self _ _
      (j₁.stays st (List.subset_cons_self ..))) ?_
    rintro ⟨v, s₂⟩ ⟨_, t₂⟩ ⟨rfl, j₂⟩
    refine .pure (.inr ⟨rfl, rfl, j₂.below ▸ i _ _, j₂.below ▸ Joins.stays (u := (s', u.2)) (u' := (keep s' j l v, u.2.1, u.2.2.sent j l _)) j₂ ?_ fun _ => id⟩)
    cases l <;> exact .of rfl rfl rfl rfl rfl rfl
  · simp only [hostBy, depositBy]
    split
    swap
    · exact .pure (.inr ⟨rfl, rfl, inv, j₀⟩)
    rename_i g
    obtain ⟨gv, i, st⟩ := k.deposit j y _ u _ inv g.1 g.2.choose_spec
    obtain ⟨helper, honest⟩ := mem_sdiff.1 g.2.choose_spec.1
    rw [lawWith_map, lawWith_map]
    refine Coupled.map ((along_give (k.facts _ _ _ _ _ _ _ _ i) slots clash key gv honest (mem_sdiff.1 helper).2 _ _ (j₀.stays st fun _ => id)).mono ?_
      le_rfl le_rfl)
    rintro ⟨v, s₂⟩ ⟨_, t₂⟩ ⟨rfl, j₂⟩
    exact .inr ⟨rfl, rfl, j₂.below ▸ i, j₂.below ▸ j₂⟩
  · simp only [hostBy, answerBy]
    split
    swap
    · exact .pure (.inr ⟨rfl, rfl, inv, j₀⟩)
    rename_i v r hv hr
    split
    · exact .pure (.inr ⟨rfl, rfl, inv, j₀⟩)
    obtain ⟨d, i⟩ := k.answer a j e v r u _ inv hv hr
    rw [lawWith_map, lawWith_map]
    by_cases clash : Clash L (title (digests u.1 j) (.answer a v e) :: log)
    · exact Coupled.map (coupled_all _ fun _ _ _ => .inl clash)
    refine Coupled.map ((along_send (u := (u, pool, log)) (k.facts _ _ _ _ _ _ _ _ inv) slots clash key d List.mem_cons_self _ _
      (j₀.stays (.of rfl rfl rfl rfl rfl rfl) (List.subset_cons_self ..))).mono ?_ le_rfl le_rfl)
    rintro ⟨m, s₂⟩ ⟨_, t₂⟩ ⟨rfl, j₂⟩
    exact .inr ⟨rfl, rfl, j₂.below ▸ i _, j₂.below ▸ j₂.stays (u' := (_, u.2)) (.of rfl rfl rfl rfl rfl rfl) fun _ => id⟩

theorem stepTables_of (kept : StepKept) : StepTables := fun p F panel C C' K X L N ν Y show' B RB opens Z w P ε _ ok => by
  have slots : Slotted F.rings := ok.slots
  rw [starPr, starPr, Env.Pr, Env.Pr, Run.Keyed.law_star, Run.Keyed.law_star, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)) (mean_mono _ fun f hf => ?_)
  rw [left_law, right_law, PMF.map_comp, PMF.map_comp, mean_map, mean_map]
  refine mean_coupled (fun a : (Prop × List (Title F.rings F.Dg)) × Left X => Clean L a.1) (fun b : (Prop × List (Title F.rings F.Dg)) × Right X => b.1.1) ?_
  simp only [inner, lawWith_sample_seq]
  refine coupled_binds _ fun key _ => coupled_binds _ fun o _ => ?_
  obtain ⟨Inv, k⟩ := kept p F panel C C' K X L N ν B RB opens Z w key
  rw [lawWith_seq, lawWith_seq, lawWith_serve, lawWith_serve]
  refine coupled_seq (Coupled.map (Rel := fun a b => Clash L a.1.2.2.2 ∨ a.1 = b.1 ∧ Near a.2 b.2) ((run_until (Bad := fun a => Clash L a.1.2.2)
    (coupled_host k slots) (fun c a e r hr => ?_) (P o) (t := (_, fun _ => none, fun _ => none, f)) ⟨rfl, k.first f hf, ⟨fun _ _ => rfl, rfl, rfl⟩, rfl,
      ⟨nofun, fun _ _ h => absurd rfl h⟩, ⟨nofun, fun _ _ h => absurd rfl h⟩⟩).mono
      (fun a b e => e.imp id fun e => ⟨Prod.ext e.1 e.2.1, e.2.2.2.near⟩) le_rfl le_rfl)) ?_
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact e.mono (lawWith_leaves (host_log _ c a.1) _ y hy)
  rintro ⟨r, s⟩ ⟨_, t⟩ (e | ⟨rfl, n⟩)
  · exact coupled_all _ fun y hy _ c => (c.2 (lawWith_leaves (P := fun y : Prop × List (Title F.rings F.Dg) => y.2 = r.2.2.2)
      (Ends.seq _ fun _ => by exact rfl) _ y hy ▸ e)).elim
  · let y : Above X (Prop × List (Title F.rings F.Dg)) := accepts (fun z => outer (.inr z)) 55 key.pub.pk r.1.1 r.1.2 >>= fun a =>
      pure (a ∧ r.2.1.1.base.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.1.1.base.desk.book.signed, r.2.2.2)
    have q (o : ((F.setting C C').Both ⊕ Bytes) ⊕ Table F.rings → Bool) (h : ∀ z, o (.inl (.inr z)) = false) : y.Calls o 0 :=
      Calls.bind_le (Calls.accepts (hash := fun z => outer (.inr z)) (k := 0) (fun z => Calls.call_zero (h z) 0) _ _ _ _) (fun _ => Calls.pure _ 0) le_rfl
    refine ((coupled_code y (q _ fun _ => rfl) n (walk_leaves (q _ fun _ => rfl) (Ends.triv _) _)).mono (fun a b e c => e.1 ▸ c.1) le_rfl le_rfl).of_eqs ?_ rfl
    simp only [y, lifted, via_bind, via_accepts', via_pure]
    congr 3

end MoulinCores.Run.First.Keyed
