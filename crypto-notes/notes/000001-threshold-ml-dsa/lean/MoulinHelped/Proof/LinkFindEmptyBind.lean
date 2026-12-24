import MoulinHelped.Proof.CallShutBase
import MoulinHelped.Proof.LinkFindPlan
import MoulinHelped.Proof.LinkPlaceEasy
open Common.Hop
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Finding MoulinHelped.ByteBlame.Road.Cells
open Moulin.Engine (nth)
variable {G : Setup} {β : Type} {k : Kit G} {g : Fix'} {s s' : HiddenStore G} {σ σ' : Mach G} {Y : Bytes → Prop}

def Numbered (s : HiddenStore G) : Prop := (∀ c, .inl c ∈ s.names → c < s.names.length) ∧ ∀ x ∈ s.made, x.2 < s.names.length
def Sourced (s : HiddenStore G) : Prop := (∀ p ∈ s.disclosed, .inl p.1 ∈ s.names) ∧ Numbered s
structure Sw (Y : Bytes → Prop) (s s' : HiddenStore G) : Prop where
  (shown : s.disclosed <+: s'.disclosed) (names : s.names <+: s'.names) (src : Sourced s → Sourced s')
  (fixed : ∀ e ∈ s'.fixed, e ∈ s.fixed ∨ e.1.2.2.1 ≠ label "dither" ∨ Y e.1.2.2.2)
theorem Sw.refl (s : HiddenStore G) : Sw Y s s := ⟨List.prefix_rfl, List.prefix_rfl, id, fun _ => .inl⟩
theorem Sw.trans {s'' : HiddenStore G} (h : Sw Y s s') (u : Sw Y s' s'') : Sw Y s s'' :=
  ⟨h.shown.trans u.shown, h.names.trans u.names, u.src ∘ h.src, fun e m => (u.fixed e m).elim (h.fixed e) .inr⟩
theorem sw_of (a : s'.disclosed = s.disclosed) (b : s.names <+: s'.names) (c : s'.fixed = s.fixed)
    (d : Numbered s → Numbered s' := by exact id) : Sw Y s s' :=
  ⟨a ▸ List.prefix_rfl, b, fun h => ⟨fun p m => b.subset (h.1 p (a ▸ m)), d h.2⟩, fun _ m => .inl (c ▸ m)⟩
theorem numbered_add {e} {made} (h : Numbered s) (a : ∀ c, e = .inl c → c ≤ s.names.length) (b : ∀ x ∈ made, x.2 ≤ s.names.length) :
    Numbered { s with names := s.names ++ [e], made := made } :=
  ⟨fun c m => by
    rw [List.length_append]; rcases List.mem_append.1 m with m | m
    exacts [(h.1 c m).trans (Nat.lt_succ_self _), Nat.lt_succ_of_le (a c (List.mem_singleton.1 m).symm)],
    fun x m => by rw [List.length_append]; exact Nat.lt_succ_of_le (b x m)⟩
theorem sw_draws (x : Place) (h : Bool) (n : x.2.2.1 ≠ label "dither") : At (onCells g) (fun r => Sw Y s r.2) (s.draws x h) := by
  unfold HiddenStore.draws; split
  · exact at_pure (.refl _)
  split_ifs
  · exact at_map (at_any fun _ => .refl _)
  · exact at_map (at_any fun _ => ⟨List.prefix_rfl, List.prefix_rfl, id, fun e m => (List.mem_append.1 m).imp_right fun m => by
      cases List.mem_singleton.1 m; exact .inl n⟩)
theorem sw_plain (y : SecretCall G) (h : ∀ n z r, y = .dither n z r → ∀ j, Y (encode (z ++ [le 2 j]))) :
    At (onCells g) (fun r => Sw Y s r.2) (Linking.plain k s y) := by
  have same {α : Type} (p : Sh α) (f : α → y.Reply) : At (onCells g) (fun r => Sw Y s r.2) ((fun a => (f a, s)) <$> p) := at_map (at_any fun _ => .refl _)
  cases y with
  | hedge | source => exact at_pure (.refl _)
  | ask | hash | nonce | outside | commitHash | wideMask => exact same _ _
  | seed => exact at_pure (sw_of rfl (List.prefix_append ..) rfl fun u => numbered_add u (by rintro _ ⟨⟩; rfl) fun x m => (u.2 x m).le)
  | enc e =>
    cases e <;> simp only [Linking.plain, HiddenStore.answer] <;> (try split_ifs) <;>
      first | exact at_map (at_any fun _ => sw_of rfl List.prefix_rfl rfl) | exact at_pure (.refl _)
  | pair =>
    refine at_map ?_; dsimp only; split
    · exact at_bind (at_true _) fun _ _ => at_bind (at_true _) fun _ _ => at_pure (sw_of rfl List.prefix_rfl rfl)
    · refine at_pure ?_; split_ifs <;> exact sw_of rfl List.prefix_rfl rfl
  | run =>
    refine at_map ?_; dsimp only; split
    · exact at_map (at_any fun _ => sw_of rfl (List.prefix_append ..) rfl fun u => numbered_add u nofun fun x m => (u.2 x m).le)
    · refine at_pure (sw_of rfl (List.prefix_append ..) rfl fun u => ?_)
      have w (x) : (s.made.lookup x).getD s.names.length ≤ s.names.length := by
        rcases e : s.made.lookup x with _ | v
        exacts [le_rfl, (u.2 _ (lookup_mem e)).le]
      exact numbered_add u (by rintro _ ⟨⟩; exact w _) fun x m => (List.mem_append.1 m).elim (fun m => (u.2 x m).le) fun m => by
        cases List.mem_singleton.1 m; exact w _
  | tag => exact at_map (at_any fun _ => sw_of rfl List.prefix_rfl rfl)
  | check => simp only [Linking.plain, HiddenStore.answer]; split_ifs; exacts [at_pure (.refl _), at_map (at_any fun _ => .refl _)]
  | onlinePad n y h =>
    simp only [Linking.plain, HiddenStore.answer]; rcases s.pairs.getD n (.inr []) with c | b
    exacts [sw_draws _ _ (by show label "pad" ≠ _; decide), at_map (at_any fun _ => .refl _)]
  | draws n x =>
    simp only [Linking.plain, HiddenStore.answer]
    rcases e : x.input with _ | y
    · exact at_pure (.refl _)
    rcases s.names.getD n (.inr []) with c | b
    exacts [sw_draws _ _ fun u => Cells.spot_label e (by rw [show label y.1 = _ from u]; simp), at_map (at_any fun _ => .refl _)]
  | dither n z r =>
    simp only [Linking.plain, HiddenStore.answer]; split_ifs
    · exact at_map (at_any fun _ => ⟨List.prefix_rfl, List.prefix_rfl, id, fun e m => (List.mem_append.1 m).imp_right fun m => by
        obtain ⟨j, -, rfl⟩ := mem_points.1 m; exact .inr (h _ _ _ rfl j)⟩)
    · exact at_map (at_any fun _ => .refl _)
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [Linking.plain, HiddenStore.answer]; rcases x.input with _ | y
      exacts [at_pure (.refl _), at_map (at_any fun _ => .refl _)]
    · exact same _ _
  | disclose n l =>
    simp only [Linking.plain, HiddenStore.answer]; split
    · exact at_pure (.refl _)
    · rename_i c e
      exact at_map (at_any fun _ => ⟨List.prefix_append .., List.prefix_rfl, fun u => ⟨fun p m => (List.mem_append.1 m).elim (u.1 p) fun m => by
        cases List.mem_singleton.1 m; exact List.mem_of_getElem? (some_of_getD e), u.2⟩, fun _ m => .inl (by simpa using m)⟩)
def Fine' (Y : Bytes → Prop) : StepCall G ⊕ SecretCall G → Prop
  | .inl y => ∀ z, Leaves (fun r => Place.Kept' z r.2) (y.answer z)
  | .inr y => ∀ n z r, y = .dither n z r → ∀ j, Y (encode (z ++ [le 2 j]))
theorem kept_trans {a b c : GameState G} (h : Place.Kept' a b) (u : Place.Kept' b c) : Place.Kept' a c :=
  ⟨fun e x m => let ⟨y, m', s⟩ := h.1 e x m; let ⟨z, m'', s'⟩ := u.1 e y m'
    ⟨z, m'', fun n => (s'.1 fun q => n (List.length_eq_zero_iff.1 (by have := s.2.2.1; rw [q] at this; exact Nat.le_zero.1 this))).trans (s.1 n),
      fun n => (s'.2.1 (n.trans s.2.2.1)).trans (s.2.1 n), s.2.2.1.trans s'.2.2.1, s'.2.2.2 ∘ s.2.2.2⟩, u.2 ∘ h.2⟩
theorem at_fine {p : Low G β} (u : Only (Fine' Y) p) (τ : Low' G) :
    At g (fun r => Sw Y τ.2.1 r.2.2.1 ∧ Place.Kept' τ.1 r.2.1) (p.serve (Linking.low k) τ) := by
  induction p generalizing τ with
  | ret a => exact at_pure ⟨.refl _, .of_eq rfl⟩
  | draw p f ih => exact at_draw fun b => ih b (u b) τ
  | ask x f ih =>
    refine at_bind (P := fun r => Sw Y τ.2.1 r.2.2.1 ∧ Place.Kept' τ.1 r.2.1) ?_ fun r e =>
      (ih r.1 (u.2 r.1) r.2).mono fun _ e' => ⟨e.1.trans e'.1, kept_trans e.2 e'.2⟩
    rcases x with x | x
    · refine at_map fun r m => ⟨.refl _, ?_⟩
      rw [Place.fixed_onOra] at m; exact Place.leaves_fixed _ (u.1 _) r m
    · exact at_map (at_cell g (at_map ((sw_plain x u.1).mono fun _ e => ⟨e, .of_eq rfl⟩)))
theorem only_vault (x : Vault G) (h : ∀ l r p e, x = .step l r p → l.runBelow = .inl e → l.n = 2 → ∀ c j, Y (encode (l.dither c ++ [le 2 j]))) :
    Only (Fine' Y) (x.answer false) := by
  have after (y : OnlineMove G) : Only (Fine' Y) (bare (.move (.online y))) :=
    ⟨fun z => Linking.Place.leaves_mono (Place.move_after y z) fun _ q => .of_eq (by rw [q]), fun _ => trivial⟩
  have sec {y : SecretCall G} (n : ∀ a b c, y ≠ .dither a b c) : Only (Fine' Y) (safely y) := ⟨fun _ _ _ e => (n _ _ _ e).elim, fun _ => trivial⟩
  have seeds (l : Link G) (c d) : Only (Fine' Y) (l.discloseSeeds false c d) := only_map _ (only_mapM fun _ => sec nofun)
  have pads (l : Link G) : Only (Fine' Y) (l.pads false) := only_map _ (only_mapM fun _ => only_seq (only_map _ (sec nofun)) (sec nofun))
  have short (y : StepCall G) (u : ∀ z, Leaves (fun r => r.2.1 = z.1) (y.answer z)) : Only (Fine' Y) (bare y) :=
    ⟨fun z => Linking.Place.leaves_mono (u z) fun _ q => .of_eq (by rw [q]), fun _ => trivial⟩
  cases x with
  | ora => exact after _
  | look => exact only_map _ (after _)
  | sign => exact after _
  | peek => exact after _
  | count => exact only_map _ ⟨fun z => Linking.Place.leaves_mono (Place.move_look z) fun _ q => .of_eq (by rw [q]), fun _ => trivial⟩
  | start j t => exact ⟨Place.move_start j t, fun _ => trivial⟩
  | sec y free => exact sec fun _ _ _ e => by subst e; cases free
  | audit => exact seeds ..
  | owed l =>
    have two (y j) : Only (Fine' Y) (l.signed y j) := only_seq (only_map _ (sec nofun)) (sec nofun)
    exact only_map _ (only_mapM fun j => only_bind (two _ j) fun _ => only_map _ (only_ite (two _ j) (only_pure _)))
  | fastSign l c ts msg =>
    simp only [Vault.answer]
    exact only_bind (pads l) fun _ => short _ fun ⟨w, s⟩ => leaves_map _ fun _ => rfl
  | abort l =>
    simp only [Vault.answer]; split
    swap; · exact only_pure _
    refine only_bind ⟨fun z => ?_, fun _ => trivial⟩ fun _ => ?_
    · obtain ⟨y, w, e, u, -⟩ := Place.move_stop _ z; rw [e]; exact u
    · split
      exacts [only_seq (only_map _ (seeds ..)) (only_map _ (only_mapM fun _ => sec nofun)), only_pure _]
  | step l r p =>
    simp only [Vault.answer]
    rcases e : l.runBelow with e' | e'
    swap
    · simp only [Sum.elim_inr]
      split
      · exact only_bind (pads l) fun _ => short _ fun ⟨w, s⟩ => leaves_map _ fun _ => rfl
      · exact ⟨fun z => Linking.Place.leaves_mono (Place.next_world _ r p z) fun _ q => .of_eq (by rw [q]), fun _ => trivial⟩
    have arc (o i j) : Only (Fine' Y) (l.streamsFor o i j) := by
      have one (u b) : Only (Fine' Y) (if u = Use.online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] b)
          else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u b)) else pure 0 : Low G Drawn) :=
        only_ite (sec nofun) (only_ite (sec nofun) (only_pure _))
      exact only_bind (only_mapM fun u => only_seq (only_map _ (one u false)) (one u true)) fun _ => only_pure _
    have last (d v named) : Only (Fine' Y) (bare (.reply e' r named d v)) := ⟨fun z => Place.reply_kept z _ _ _ _ _, fun _ => trivial⟩
    refine only_bind (only_mapM fun j => only_seq (only_map _ (arc ..)) (arc ..)) fun _ => ?_
    have wide (d named) : Only (Fine' Y) (if l.n = 23 ∧ (l.task matches .keygen _) ∧ ¬ false then safely .wideMask >>= fun v => bare (.reply e' r named d v)
        else pure 0 >>= fun v => bare (.reply e' r named d v)) :=
      only_ite (only_bind (sec nofun) fun _ => last ..) (only_bind (only_pure _) fun _ => last ..)
    by_cases a : l.n = 2 ∧ ¬ false
    · rw [if_pos a]
      exact only_bind (only_mapM fun ⟨x, c⟩ => ⟨fun _ _ _ u j => by cases u; exact h l r p e' rfl e a.1 c j, fun _ => trivial⟩) fun _ => wide ..
    · rw [if_neg a]; exact only_bind (only_pure _) fun _ => wide ..
structure On (σ σ' : Mach G) : Prop where
  (shown : (sh σ).disclosed <+: (sh σ').disclosed) (names : (sh σ).names <+: (sh σ').names) (firsts : σ.2.firsts <:+ σ'.2.firsts)
  (kept : Place.Kept' σ.1.1 σ'.1.1)
theorem On.refl (σ : Mach G) : On σ σ := ⟨List.prefix_rfl, List.prefix_rfl, List.suffix_rfl, .of_eq rfl⟩
theorem On.trans {σ'' : Mach G} (h : On σ σ') (u : On σ' σ'') : On σ σ'' :=
  ⟨h.shown.trans u.shown, h.names.trans u.names, h.firsts.trans u.firsts, kept_trans h.kept u.kept⟩
structure Tied (σ : Mach G) : Prop where
  src : Sourced (sh σ)
  dith : ∀ e ∈ (sh σ).fixed, e.1.2.2.1 = label "dither" → ∃ y ∈ σ.2.seconds, ∃ c j, e.1.2.2.2 = encode (y.2.dither c ++ [le 2 j])
  known : σ.2.misplaced = false → ∀ y ∈ σ.2.seconds, ∃ f ∈ σ.2.firsts, f.2.2.party = y.2.party ∧ f.2.2.task = y.2.task ∧ f.2.2.sid = y.2.sid
theorem tied_begun (pk : Party G → Bytes) (x) : Tied (begun pk x).2 := ⟨⟨nofun, nofun, nofun⟩, nofun, fun _ => nofun⟩
theorem step_on {x y} (m : (y, σ') ∈ (fixed g (hostM k x σ)).support) : On σ σ' ∧ (Tied σ → Tied σ') := by
  rw [hostM, fixed_map, PMF.mem_support_map_iff] at m
  obtain ⟨r, m, e⟩ := m
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  set μ := σ.2.note σ.1.1 σ.1.2.1 x r.1 with hμ
  have w : σ.2.firsts <:+ μ.firsts ∧ σ.2.seconds ⊆ μ.seconds ∧ (μ.misplaced = false → σ.2.misplaced = false) ∧
      (∀ l r p e, x = .step l r p → l.runBelow = .inl e → l.n = 2 → (e, l) ∈ μ.seconds) ∧ ∀ y ∈ μ.seconds, y ∈ σ.2.seconds ∨
        (μ.misplaced = false → ∃ f ∈ σ.2.firsts, f.2.2.party = y.2.party ∧ f.2.2.task = y.2.task ∧ f.2.2.sid = y.2.sid) := by
    have calm : μ.misplaced = false → σ.2.misplaced = false ∧ σ.2.Places σ.1.1 σ.1.2.1 x r.1 := by simp [hμ, Watch.note]
    cases x with
    | step l r' p =>
      rcases e : l.runBelow with e' | e'
      swap; · exact ⟨by simp [hμ, Watch.note, e], by simp [hμ, Watch.note, e], fun u => (calm u).1, (by rintro _ _ _ _ ⟨⟩ u; cases e.symm.trans u), by simp [hμ, Watch.note, e]; tauto⟩
      refine ⟨?_, ?_, fun u => (calm u).1, ?_, fun y my => ?_⟩
      · simp only [hμ, Watch.note, e, Sum.elim_inl]; split_ifs; exacts [List.suffix_cons .., List.suffix_rfl, List.suffix_rfl]
      · simp only [hμ, Watch.note, e, Sum.elim_inl]; split_ifs; exacts [fun _ u => u, List.subset_cons_self .., fun _ u => u]
      · rintro _ _ _ _ ⟨⟩ u n; cases e.symm.trans u; simp [hμ, Watch.note, e, n]
      · simp only [hμ, Watch.note, e, Sum.elim_inl] at my; split_ifs at my with n1 n2
        exacts [.inl my, (List.mem_cons.1 my).symm.imp_right fun v u => by
          obtain ⟨⟨f, mf, -, a, b, c, -⟩, -⟩ := (((calm u).2.1 e' e).2 n2).1; subst v; exact ⟨f, mf, a, b, c⟩, .inl my]
    | sec y => cases y <;> exact ⟨List.suffix_rfl, fun _ u => u, fun u => (calm u).1, nofun, fun _ => .inl⟩
    | _ => exact ⟨List.suffix_rfl, fun _ u => u, fun u => (calm u).1, nofun, fun _ => .inl⟩
  obtain ⟨a, b⟩ := at_fine (Y := fun z => ∃ y ∈ μ.seconds, ∃ c j, z = encode (y.2.dither c ++ [le 2 j]))
    (only_vault x fun l r p e u v n c j => ⟨_, w.2.2.2.1 l r p e u v n, c, j, rfl⟩) σ.1 r m
  refine ⟨⟨a.shown, a.names, w.1, b⟩, fun t => ⟨a.src t.src, fun e me u => ?_, fun u y my => ?_⟩⟩
  · rcases a.fixed e me with v | v | v
    exacts [(t.dith e v u).imp fun _ q => ⟨w.2.1 q.1, q.2⟩, (v u).elim, v]
  · exact ((w.2.2.2.2 y my).elim (t.known (w.2.2.1 u) y) fun q => q u).imp fun _ q => ⟨w.1.subset q.1, q.2⟩
theorem path_on {p : Prog (Vault G) Vault.Reply β} {b} (h : Path k g p σ b σ') : On σ σ' ∧ (Tied σ → Tied σ') := by
  induction p generalizing σ with
  | ret a => cases h.2; exact ⟨.refl _, id⟩
  | draw p f ih => obtain ⟨a, -, h⟩ := h; exact ih a h
  | ask x f ih =>
    obtain ⟨y, σ₁, st, h⟩ := h
    exact ⟨(step_on st.1).1.trans (ih y h).1, (ih y h).2 ∘ (step_on st.1).2⟩
theorem steady_on (z₀ : St G) : Steady k g fun z => On z₀.2 z.2 ∧ Tied z.2 := fun _ _ _ _ h m =>
  ⟨h.1.trans (path_on m).1, (path_on m).2 h.2⟩

theorem seen_cases (x : Dig) {w : String} (y : List Bytes) (cl : Clean s) (n : label w ≠ label "audit") :
    (List.ofFn x ∉ s.disclosed.map (·.2) ∧ seen g s w (List.ofFn x :: y) = cellAt g (.inl x) w y) ∨
      ∃ c, (c, List.ofFn x) ∈ s.disclosed ∧ seen g s w (List.ofFn x :: y) = eval (onCells g) (s.own (2, c, label w, encode y)) := by
  unfold seen HiddenStore.ask
  rcases e : s.disclosed.find? fun p => label w ≠ label "audit" ∧ encode [p.2] <+: encode (List.ofFn x :: y) with _ | p
  · refine .inl ⟨fun m => ?_, by simp only [e]; rfl⟩
    obtain ⟨p, mp, q⟩ := List.mem_map.1 m
    exact List.find?_eq_none.1 e p mp (decide_eq_true ⟨n, q ▸ ⟨encode y, (encode_append [_] y).symm⟩⟩)
  · have mp := List.mem_of_find?_eq_some e
    have q : p.2 = List.ofFn x := prefix_eq (List.length_ofFn ..) (cl.shown p mp).1 (by have := List.find?_some e; simp only [decide_eq_true_eq] at this; exact this.2)
    refine .inr ⟨p.1, q ▸ mp, ?_⟩
    simp only [e]
    rw [q, show encode (List.ofFn x :: y) = encode [List.ofFn x] ++ encode y from encode_append [_] y, List.drop_left]
theorem own_plain {x : Place} (h : ∀ e ∈ s.fixed, e.1 ≠ x) : eval (onCells g) (s.own x) = g (.inr (.own x)) := by
  rw [HiddenStore.own, List.lookup_eq_none_iff.2 fun p m => by simpa using (h p m).symm]; rfl
theorem bound_free (cl : Clean s) {c w y} (h : w ∈ ["key", "seed"]) : ∀ e ∈ s.fixed, e.1 ≠ (2, c, label w, y) := fun e m u => by
  rcases cl.fixed e m with ⟨_, _, -, -, v⟩ | ⟨_, _, _, _, -, v, -⟩
  · exact v.1 (by rw [u]; exact List.mem_map_of_mem (by simp at h ⊢; tauto))
  · obtain ⟨j, -, rfl⟩ := mem_points.1 v
    have : label "dither" = label w := congrArg (·.2.2.1) u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact absurd this (by decide)
theorem seen_stay (F : Facts) (cl : Clean s) (cl' : Clean s') (src : Sourced s) (e : Later g s s') (x : Dig) {w : String}
    (y : List Bytes) (n : label w ≠ label "audit") (h : List.ofFn x ∈ s.disclosed.map (·.2) ∨ List.ofFn x ∉ s'.disclosed.map (·.2)) :
    seen g s' w (List.ofFn x :: y) = seen g s w (List.ofFn x :: y) := by
  by_cases c : List.ofFn x ∈ s.disclosed.map (·.2)
  · obtain ⟨p, mp, q⟩ := List.mem_map.1 c
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (src.1 p mp)
    have sh : Shows s i (List.ofFn x) := ⟨List.length_ofFn .., .inr ⟨p.1, hi, q ▸ mp⟩⟩
    have st : Stands g s i w y (eval (onCells g) (s.gAt (.inl p.1) w y)) := ⟨_, hi, rfl, by rintro _ ⟨⟩; exact .inr (.inr (.inl (List.mem_map_of_mem mp)))⟩
    rw [F.seenOf G g s i _ w y _ cl sh st n, F.seenOf G g s' i _ w y _ cl' (e.shows _ _ sh) (e.stands _ _ _ _ st) n]
  · have c' := h.resolve_left c
    rcases seen_cases (g := g) x y cl n with ⟨-, a⟩ | ⟨_, a, -⟩
    swap; · exact (c (List.mem_map.2 ⟨_, a, rfl⟩)).elim
    rcases seen_cases (g := g) x y cl' n with ⟨-, b⟩ | ⟨_, b, -⟩
    exacts [b.trans a.symm, (c' (List.mem_map.2 ⟨_, b, rfl⟩)).elim]
end MoulinHelped.ByteBlame.Road.Empty
