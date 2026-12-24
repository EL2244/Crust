import LedgerRules.CollisionUniverse
/-! Byte adversaries: hash calls and written bytes are parsed by the words held. Typed records give the discipline. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Law
open LedgerRules.Criterion Classical
variable {W G A : Type} [DecidableEq W] [Inhabited W] {a : Nat}
/-- c codes constants, un names each byte word as a constant; tg codes (tag, arity), one to one on Tg; ty g n j: place j holds a number -/
structure Code (W G : Type) (a : Nat) where
  c : Term → W
  un : W → Term
  tg : Nat → Nat → G
  Tg : Nat → Nat → Prop
  ty : Nat → Nat → Nat → Bool
  un_cst : ∀ w, cst (un w) = true
  c_un : ∀ w, c (un w) = w
  ti : ∀ g n g' n', Tg g n → Tg g' n' → tg g n = tg g' n' → g = g' ∧ n = n'
  le : ∀ g n, Tg g n → n ≤ a
/-- sees bytes; calls the hash on a tag and words, or names a request and writes bytes -/
abbrev BAdv (W A : Type) := List A × Doc W → (Nat × List W) ⊕ (A × Doc W)
variable (e : Code W G a)
namespace Code
def prs (f : List W) (w : W) : Term := if w ∈ f then .seed (f.idxOf w) else e.un w
def call (f : List W) (g : Nat) (ws : List W) : List Term := ws.zipIdx.map fun y => if e.ty g ws.length y.2 then e.un y.1 else e.prs f y.1
def strat (B : BAdv W A) : Strat W A := fun o => match B o with
  | .inl q => .inl (.h q.1 (.ofList (e.call o.2.words q.1 q.2))) | .inr q => .inr (q.1, dmap (e.prs o.2.words) q.2)
/-- typed record, or canonical constant -/
def Wt (x : Term) : Prop := (cst x = true → e.un (e.c x) = x) ∧ ∀ g y, x = .h g y → y = .ofList y.args ∧ e.Tg g y.args.length ∧
  ∀ j z, y.args[j]? = some z → e.ty g y.args.length j = true → cst z = true
/-- at a place for words -/
def Wp (T : Term → Prop) (y : Term) : Prop := T y ∨ ∃ g x j, Sub T (.h g x) ∧ x.args[j]? = some y ∧ e.ty g x.args.length j = false
variable {e} {l : Term → W} {v : List Term}
theorem cst_run {r} (z : cst r = true) : r.run v = r := by cases r <;> first | rfl | cases z
theorem cst_wf {r ok} (z : cst r = true) : Term.built ok false r = true := by cases r <;> first | rfl | cases z
theorem prs_cases (w) : (e.prs (v.map l) w).run v ∈ v ∧ l ((e.prs (v.map l) w).run v) = w ∧ (∃ k < v.length, e.prs (v.map l) w = .seed k) ∨
    w ∉ v.map l ∧ e.prs (v.map l) w = e.un w := by
  unfold prs; split <;> rename_i m
  · have h := List.idxOf_lt_length_of_mem m; have g := List.getElem_idxOf h; rw [List.getElem_map] at g; rw [List.length_map] at h
    have : (Term.seed ((v.map l).idxOf w)).run v = v[(v.map l).idxOf w] := by simp [Term.run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    exact .inl ⟨this ▸ List.getElem_mem _, this ▸ g, _, h, rfl⟩
  · exact .inr ⟨m, rfl⟩
theorem un_lab (k : Coded e.c l) (w) : l ((e.un w).run v) = w := by rw [cst_run (e.un_cst w), k _ (e.un_cst w), e.c_un]
theorem prs_lab (k : Coded e.c l) (w) : l ((e.prs (v.map l) w).run v) = w := (prs_cases w).elim (·.2.1) fun h => h.2 ▸ un_lab k w
theorem obs_words (t : Tape A) : (t.obs l).2.words = t.vis.map l := dmap_words _ _
theorem built_list {ok} : ∀ {L : List Term}, (∀ x ∈ L, Term.built ok false x = true) → Term.built ok true (.ofList L) = true
  | [], _ => rfl | x :: L, h => by simp only [Term.ofList, Term.built, h x (.head _), built_list fun y m => h y (.tail _ m), Bool.and_self]
theorem call_lab (k : Coded e.c l) (g ws) : ((e.call (v.map l) g ws).map (·.run v)).map l = ws := by
  simp only [call, List.map_map]; conv => rhs; rw [← List.zipIdx_map_fst 0 ws]
  exact List.map_congr_left fun y _ => by simp only [Function.comp]; split; exact un_lab k _; exact prs_lab k _
variable {B : BAdv W A} {t : Tape A}
/-- a call is an admitted ask, and under real labels its answer is the function at the point called -/
theorem byte_ask {U} {o : Om W G a U} {g ws} (h : B (t.obs (labR U e.c e.tg o)) = .inl (g, ws)) : ∃ r, e.strat B (t.obs (labR U e.c e.tg o)) = .inl r ∧ r.wf = true ∧
    labR U e.c e.tg o (r.run t.vis) = o.1 (mkPt e.tg g ws) := by
  refine ⟨.h g (.ofList (e.call (t.obs (labR U e.c e.tg o)).2.words g ws)), by simp only [strat, h], ?_, by rw [obs_words, Term.run, run_list, labR_h, args_list, call_lab (coded_R _ _ _ _)]⟩
  simp only [Term.wf, Term.built, Bool.false_or]; refine built_list fun x m => ?_
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 m; unfold prs; split; exact cst_wf (e.un_cst _); split; rfl; exact cst_wf (e.un_cst _)
/-- a written document is admitted, and its labels are the bytes written -/
theorem byte_mv (k : Coded e.c l) {q d} (h : B (t.obs l) = .inr (q, d)) : ∃ i, e.strat B (t.obs l) = .inr (q, i) ∧
    (∀ r ∈ i.words, cst r = true ∨ ∃ k < t.vis.length, r = .seed k) ∧ dmap l (dmap (·.run t.vis) i) = d := by
  refine ⟨dmap (e.prs (t.obs l).2.words) d, by simp only [strat, h], fun r m => ?_, ?_⟩
  · rw [dmap_words, obs_words] at m; obtain ⟨w, _, rfl⟩ := List.mem_map.1 m
    exact (prs_cases w).elim (.inr ·.2.2) fun h => .inl (h.2 ▸ e.un_cst w)
  · rw [dmap_dmap, dmap_dmap, obs_words, dmap_congr (g := id) fun w _ => prs_lab k w]; clear h; induction d <;> simp_all [dmap]
theorem sub_cases {T T' : Term → Prop} (m : ∀ x, T x → Sub T' x ∨ cst x = true) {x} (h : Sub T x) : Sub T' x ∨ T x ∧ cst x = true := by
  induction h with
  | base p => exact (m _ p).imp_right fun k => ⟨p, k⟩
  | arg _ q i => exact .inl (i.elim (·.arg q) fun k => by cases k.2)
theorem sub_or {T T' : Term → Prop} {x} (h : Sub (fun x => T x ∨ T' x) x) : Sub T x ∨ Sub T' x := by
  induction h with | base p => exact p.imp .base .base | arg _ q i => exact i.imp (·.arg q) (·.arg q)
theorem wt_un (w) : e.Wt (e.un w) := ⟨fun _ => by rw [e.c_un], fun _ _ q => by have := e.un_cst w; rw [q] at this; cases this⟩
end Code
namespace Exp
open Code
variable (X : Exp W A)
def ins (p : X.Pl) (x : Term) : Prop := ∃ d ∈ p.ms.map Move.input, x ∈ d.words
def outs (p : X.Pl) (x : Term) : Prop := ∃ d ∈ p.w.view, x ∈ d.words
/-- What the design owes: below the words it shows, records are typed, and a constant at a place for words is in Sm, unless the coalition wrote it. -/
def Hon : Prop := (∀ x, X.Sm x → e.Wt x) ∧ ∀ l n t p, X.grun l n t p → (∀ y, Sub (X.outs p) y → e.Wt y ∨ Sub (X.ins p) y) ∧
  ∀ y, e.Wp (X.outs p) y → cst y = true → X.Sm y ∨ e.Wp (X.ins p) y
variable {X e} (ok : X.Ok) (pre : X.Pre) (hon : X.Hon e) {B : BAdv W A} (hs : X.s = e.strat B) (hB : ∀ o g ws, B o = .inl (g, ws) → e.Tg g ws.length) {l : Term → W} (k : Coded e.c l)
include ok pre hon hs hB k
theorem typed : ∀ {n t p}, X.grun l n t p → (∀ x, Sub (· ∈ t.vis) x → e.Wt x) ∧ ∀ y, e.Wp (· ∈ t.vis) y → cst y = true → X.Early l n y
  | 0, _, _, r => by
    cases r.1.2.1
    exact ⟨fun x h => (by obtain ⟨_, m, _⟩ := h.subl; cases m), fun y h => h.elim nofun fun ⟨_, _, _, h, _⟩ => by obtain ⟨_, m, _⟩ := h.subl; cases m⟩
  | n + 1, t, p, r => by
    have up : ∀ {y}, X.Early l n y → X.Early l (n + 1) y := fun h => h.imp_right fun ⟨j, lt, z⟩ => ⟨j, by omega, z⟩
    have new : ∀ {t0 p0 w}, X.run l n t0 p0 → w ∉ t0.vis.map l → X.tch t (e.un w) → X.Early l (n + 1) (e.un w) := fun r0 m h =>
      .inr ⟨n, by omega, _, _, _, _, r0, r, h, by rw [k _ (e.un_cst _), e.c_un]; exact m⟩
    have r' := r; obtain ⟨⟨e0, f, o⟩, g⟩ := r'
    have mv : ∀ x, x ∈ t.vis → X.outs p x ∨ X.ins p x ∨ x ∈ t.asks := fun x m => (mem_vis.1 m).elim (fun h => .inr (.inl (by rw [← o.2.1] at h; exact h)))
      (·.elim (fun h => by rw [← o.2.2] at h; obtain ⟨_, m, u⟩ := h; obtain ⟨d, m', rfl⟩ := List.mem_map.1 m; exact .inl ⟨d, m', mem_wire.1 u⟩) fun h => .inr (.inr h))
    cases f with
    | @ask _ t0 rc f s wf =>
      have r0 : X.run l n t0 p := ⟨e0, f, o⟩; obtain ⟨i1, i2⟩ := typed ⟨r0, g⟩
      rw [hs, strat] at s; split at s <;> cases s; rename_i q hq
      rw [obs_words] at *; simp only [Term.run, run_list] at *
      generalize hL : (e.call (t0.vis.map l) q.1 q.2).map (·.run t0.vis) = L at *
      have ln : L.length = q.2.length := by simp [← hL, call]
      have el : ∀ j z, L[j]? = some z → ∃ w, (z = e.un w ∧ (e.ty q.1 L.length j = false → w ∉ t0.vis.map l)) ∨ z ∈ t0.vis ∧ e.ty q.1 L.length j = false := fun j z h => by
        rw [ln]; simp only [← hL, call, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff, Function.comp, Nat.zero_add] at h
        obtain ⟨w, _, rfl⟩ := h; refine ⟨w, ?_⟩; cases ty : e.ty q.1 q.2.length j
        · exact (prs_cases (e := e) w).elim (fun h => .inr ⟨h.1, rfl⟩) fun h => .inl ⟨by simp only [Bool.false_eq_true, if_false, h.2, cst_run (e.un_cst w)], fun _ => h.1⟩
        · exact .inl ⟨cst_run (e.un_cst w), nofun⟩
      have mv : ∀ x, x ∈ ({ t0 with asks := .h q.1 (.ofList L) :: t0.asks } : Tape A).vis → x = .h q.1 (.ofList L) ∨ x ∈ t0.vis := fun x m => by
        simp only [mem_vis, List.mem_cons] at m ⊢; rcases m with m | m | m | m <;> simp only [m, true_or, or_true]
      have sb : ∀ x, Sub (· ∈ ({ t0 with asks := .h q.1 (.ofList L) :: t0.asks } : Tape A).vis) x → x = .h q.1 (.ofList L) ∨ Sub (· ∈ t0.vis) x ∨ ∃ w, x = e.un w := fun x h => by
        induction h with
        | base m => exact (mv _ m).imp_right fun m => .inl (.base m)
        | arg _ m i =>
          rcases i with i | i | ⟨w, i⟩
          · cases i; rw [args_list] at m; obtain ⟨j, m⟩ := List.getElem?_of_mem m
            obtain ⟨w, z | z⟩ := el j _ m; exact .inr (.inr ⟨w, z.1⟩); exact .inr (.inl (.base z.1))
          · exact .inr (.inl (i.arg m))
          · have := e.un_cst w; rw [← i] at this; cases this
      refine ⟨fun x h => ?_, fun y h c => ?_⟩
      · rcases sb x h with rfl | h | ⟨w, rfl⟩
        · refine ⟨nofun, fun _ _ q => ?_⟩; cases q; rw [args_list]
          refine ⟨rfl, ln ▸ hB _ _ _ hq, fun j z m ty => ?_⟩
          obtain ⟨w, z | z⟩ := el j _ m; exact z.1 ▸ e.un_cst w; rw [z.2] at ty; cases ty
        · exact i1 x h
        · exact wt_un w
      · rcases h with h | ⟨g, x, j, h, m, ty⟩
        · rcases mv _ h with rfl | h; cases c; exact up (i2 y (.inl h) c)
        · rcases sb _ h with q | q | ⟨w, q⟩
          · have tc : X.tch _ y := (h.arg (List.mem_of_getElem? m)).mono fun _ => .inl
            cases q; rw [args_list] at m ty
            obtain ⟨w, ⟨rfl, z⟩ | z⟩ := el j _ m; exact new r0 (z ty) tc; exact up (i2 y (.inl z.1) c)
          · exact up (i2 y (.inr ⟨g, x, j, q, m, ty⟩) c)
          · have := e.un_cst w; rw [← q] at this; cases this
    | @mv _ t0 rq i v f s wr rd =>
      obtain ⟨p0, b1, b2, _⟩ := on_pre o
      have r0 : X.run l n t0 p0 := ⟨b1.trans e0, f, b2⟩; obtain ⟨i1, i2⟩ := typed ⟨r0, pre _ _ _ _ _ _ r r0⟩
      rw [hs, strat] at s; split at s <;> cases s; rename_i q hq
      rw [obs_words] at *
      have inp : ∀ x, X.ins p x ∨ x ∈ t0.asks → x ∈ t0.vis ∨ ∃ w, x = e.un w ∧ X.Early l (n + 1) x := fun x h => by
        rcases h with ⟨d, m, u⟩ | h
        · rw [o.2.1] at m; have tc : X.tch _ x := .base (.inl (mem_vis.2 (.inl ⟨d, m, u⟩)))
          rcases List.mem_append.1 m with m' | m'; exact .inl (mem_vis.2 (.inl ⟨d, m', u⟩))
          cases List.mem_singleton.1 m'; rw [dmap_dmap, dmap_words] at u; obtain ⟨w, _, rfl⟩ := List.mem_map.1 u
          refine (prs_cases (e := e) w).imp (·.1) fun h => ⟨w, ?_⟩
          simp only [h.2, cst_run (e.un_cst w)] at tc ⊢; exact ⟨trivial, new r0 h.1 tc⟩
        · exact .inl (mem_vis.2 (.inr (.inr h)))
      have sc := fun x => sub_cases (T' := (· ∈ t0.vis)) (x := x) fun x h => (inp x h).imp .base fun ⟨w, z, _⟩ => z ▸ e.un_cst w
      have j1 : ∀ x, Sub (fun x => X.ins p x ∨ x ∈ t0.asks) x → e.Wt x := fun x h =>
        (sc x h).elim (i1 x) fun h => (inp x h.1).elim (fun m => i1 x (.base m)) fun ⟨w, z, _⟩ => z ▸ wt_un w
      have j2 : ∀ y, e.Wp (fun x => X.ins p x ∨ x ∈ t0.asks) y → cst y = true → X.Early l (n + 1) y := fun y h c => h.elim
        (fun h => (inp y h).elim (fun m => up (i2 y (.inl m) c)) fun ⟨_, _, z⟩ => z)
        fun ⟨g, x, j, h, z⟩ => up (i2 y (.inr ⟨g, x, j, (sc _ h).resolve_right (fun h => nomatch h.2), z⟩) c)
      have H := hon.2 _ _ _ _ r
      have o2 : ∀ y, e.Wp (X.outs p) y → cst y = true → X.Early l (n + 1) y := fun y h c => (H.2 y h c).elim .inl fun h =>
        j2 y (h.imp .inl fun ⟨g, x, j, h, z⟩ => ⟨g, x, j, h.mono fun _ => .inl, z⟩) c
      refine ⟨fun x h => (sub_or (h.mono mv)).elim (fun h => (H.1 x h).elim id fun h => j1 x (h.mono fun _ => .inl)) (j1 x), fun y h c => ?_⟩
      rcases h with h | ⟨g, x, j, h, z⟩
      · exact (mv y h).elim (o2 y <| .inl ·) (j2 y <| .inl ·) c
      · exact (sub_or (h.mono mv)).elim (o2 y <| .inr ⟨g, x, j, ·, z⟩) (j2 y <| .inr ⟨g, x, j, ·, z⟩) c
/-- DISCIPLINE: for a parsed byte adversary every good run is valid -/
theorem valid_byte {n t p} (r : X.grun l n t p) : X.Valid a e.tg n l := by
  refine ⟨t, p, r, fun nc => ?_⟩
  obtain ⟨i1, i2⟩ := typed ok pre hon hs hB k r
  have cc : ∀ x y, Sub (· ∈ t.vis) x → Sub (· ∈ t.vis) y → cst x = true → cst y = true → l x = l y → x = y := fun x y u v a b q => by
    rw [← (i1 x u).1 a, ← (i1 y v).1 b, ← k x a, ← k y b, q]
  have ws : ∀ {x}, e.Wp (· ∈ t.vis) x → Sub (· ∈ t.vis) x := fun h => h.elim .base fun ⟨_, _, _, h, m, _⟩ => h.arg (List.mem_of_getElem? m)
  have tc : ∀ {x}, e.Wp (· ∈ t.vis) x → X.tch t x := fun h => (ws h).mono fun _ => .inl
  have wp : ∀ x y, e.Wp (· ∈ t.vis) x → e.Wp (· ∈ t.vis) y → l x = l y → x = y := fun x y u v q => by
    cases a : cst x; exact apart ok pre r nc (tc u) (tc v) a q (i2 y v)
    cases b : cst y; exact (apart ok pre r nc (tc v) (tc u) b q.symm (i2 x u)).symm
    exact cc x y (ws u) (ws v) a b q
  refine ⟨fun x u y v => wp x y (.inl u) (.inl v), fun g x g' x' u v q => ?_⟩
  replace u := (tch_or ok u).resolve_right fun s => nomatch ok.sm _ s
  replace v := (tch_or ok v).resolve_right fun s => nomatch ok.sm _ s
  obtain ⟨a1, a2, a3⟩ := (i1 _ u).2 _ _ rfl; obtain ⟨b1, b2, b3⟩ := (i1 _ v).2 _ _ rfl
  injection q with q1 q2; simp only [List.length_map] at q1; obtain ⟨rfl, ln⟩ := e.ti _ _ _ _ a2 b2 q1
  rw [a1, b1]; congr 2; refine List.ext_getElem ln fun j h h' => ?_
  have m := List.getElem?_eq_getElem h; have m' := List.getElem?_eq_getElem h'
  have q : l x.args[j] = l x'.args[j] := by simpa [List.getD_eq_getElem?_getD, m, m'] using congrFun q2 ⟨j, Nat.lt_of_lt_of_le h (e.le _ _ a2)⟩
  cases ty : e.ty g x.args.length j
  · exact wp _ _ (.inr ⟨_, _, j, u, m, ty⟩) (.inr ⟨_, _, j, v, m', ln ▸ ty⟩) q
  · exact cc _ _ (u.arg (List.getElem_mem h)) (v.arg (List.getElem_mem h')) (a3 _ _ m ty) (b3 _ _ m' (ln ▸ ty)) q
end Exp
end LedgerRules.Law
#print axioms LedgerRules.Law.Code.byte_ask
#print axioms LedgerRules.Law.Code.byte_mv
#print axioms LedgerRules.Law.Exp.valid_byte
