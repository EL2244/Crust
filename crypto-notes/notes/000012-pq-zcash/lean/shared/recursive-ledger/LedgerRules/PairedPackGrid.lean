import LedgerRules.PairedPackLift
import LedgerRules.IndexTurnLift
/-! Equal L0 (phi x) gives what an equal leak of the design gives, when closers name the G-grid anchor of the parent. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch.IndexedForms
open LedgerRules.Priv LedgerRules.AllowedLeakage
open AnchorStamps (eqC eqv_C)
/-- paths from the first block, by block number, read from the parents that L0 shows -/
def paths (l : List (Option Nat)) : List (List Nat) := l.foldl (fun ps p => match p with | some p => ps ++ [ps.getD p [] ++ [ps.length]] | none => ps) [[0]]
def join : LEv → LEv → LEv
  | .both (.send l s) (.notes n), .both (.send _ u) (.notes m) => .both (.send l { s with forms := s.forms ++ u.forms }) (.notes (n ++ m)) | x, _ => x
variable (G : Nat) (g : CoreLeakView.Dial) (dc : Decl) (C : List LedgerRules.Role)
/-- The CLOSERS' RULE: on parent p of height h the block at height G floor(h / G) -/
def rule (ps : List (List Nat)) (p : Nat) : Nat := let q := ps.getD p []; q.getD ((q.length - 1) / G * G) 0
def idx (ps : List (List Nat)) (c : Nat) : Nat := g.x ((ps.getD c []).length - 1)
/-- a form has the index of its part's anchor; sets in the order of the design's event z -/
def back (ps : List (List Nat)) (z u : LEv) : LEv := let kf (f : Form) := (((flat z).flatMap forms).map fun f => (f.p.me, f.fee, f.e)).idxOf (f.p.me, f.fee, f.e)
  let w := mv (rule G ps) (idx g ps) u
  srt kf (((flat (srt kf (fun _ => 0) w)).flatMap forms).flatMap made).idxOf w
def tX (x : List Ev) : List LEv := (lower onCoreOrd (phi g dc x) dc).map dl
@[reducible] def src : AnchorStamps.Ix := ⟨fun dc x => let ps := paths ((tX g dc x).map par); ((pairs (((phi g dc x).foldl (lowerEv onCoreOrd) { d := dc }).out.reverse.map du)).zip (CoreLeakView.run g x).t.out.reverse).map fun y =>
  back G g ps y.2 (if seen (.chain :: C) y.1.1 then y.1.1 else join y.1.1 y.1.2), fun _ till => till / 2 ^ 32⟩
instance (z) : Decidable (noOr z) := by unfold noOr; split <;> infer_instance
/-- bookkeeping: kinds of seen events, recomputable words -/
def tidy (x : List Ev) : Bool := let _ := src G g C; let T := tX g dc x; let W := tTally (uBase0 g dc x x); let c := .chain :: C; let l := (pairs T).zip (CoreLeakView.run g x).t.out.reverse
  let ps := paths (T.map par); let a := kno onA c W; let b := kno onA c T
  W.map (evS onA c) = l.map (fun y => evS onA c (back G g ps y.2 y.1.1)) && l.length = (pairs T).length && T.all (fun z => !seen c z || noOr z) &&
  a.all b.contains && b.all a.contains
def keyE (ps : List (List Nat)) (y : (LEv × LEv) × LEv × CoreLeakView.Ex) := if seen (.chain :: C) y.2.1 then zipD (.cons (relD y.2.1) .nil) (kD (rule G ps) (idx g ps) y.1.1) else some []
/-- the design's release follows from the releases of the parts and the anchor: no two closers make the same stamp from the same parts -/
def relTwo (x : List Ev) : Bool := let s := CoreLeakView.run g x; let T := tX g dc x; let ps := paths (T.map par); let l := (pairs T).zip (zs s); let k := l.flatMap fun y => (keyE G g C ps y).getD []
  (pairs T).length = (zs s).length && l.all (fun y => (keyE G g C ps y).isSome && seen (.chain :: C) y.1.1 = seen (.chain :: C) y.2.1) &&
  k.all fun p => k.all fun q => decide (p.1 = q.1 ↔ (p.2.1 ⊆ q.2.1 ∧ q.2.1 ⊆ p.2.1) ∧ CoreLeakView.cls s p.2.2 = CoreLeakView.cls s q.2.2)
/-- corL for what C sees, against the tally's events on phi x read back; no read served -/
def twoL (x : List Ev) : List Bool := let _ := src G g C
  let s := CoreLeakView.run g x; let U := uBase g dc x x; let l := U.zip (zs s); let T := U.map (·.1); let v := seen (.chain :: C)
  [RenOK (nu0 g dc x x) (nU (uBase0 g dc x x)).eraseDups (zTally g dc x x) && s.seeds.all fun y => s.t.out.all fun z => !v z || (ev onA [] z).words.all (·.2 ≠ .rcm (4 * y.2)),
   CoreLeakView.agrees g x, s.t.nodes.map (·.cls) = (((x.map DeliverySim.PostAnswers.hbit).zip T).foldl cstep2 [(0, 0, [])]).map (·.1) && NamB (bF T),
   U.length = (zs s).length && l.all fun y => eqC C y.2.1 (cv g (CoreLeakView.cls s) y.1.2.2 y.1.1),
   l.all fun y => !v y.1.1 || ok0 (fun _ till => till / 2 ^ 32) y.1.1, l.all fun y => !v y.1.1 || exOk (y.1.1, y.1.2.1) y.2.2,
   noAsk g C x, relTwo G g dc C x, tidy G g dc C x]
def two (x : List Ev) : Bool := (twoL G g dc C x).all id
/-- the tally takes every step of phi x that the design takes -/
def takes (x : List Ev) : Bool := ((phi g dc x).foldl (lowerEv onCoreOrd) { d := dc }).nos.all fun y => y.1 == 0 || !y.2
variable {G g dc C}
theorem seen_back {ps z} (u) : seen C (back G g ps z u) = seen C u := by
  have : ∀ kf kn A ε u, seen C (srt kf kn (mv A ε u)) = seen C u := fun _ _ _ _ u => by induction u <;> simp [mv, srt, seen, *]
  exact this ..
theorem hk_two {x y} (D : DOk g) (a : two G g dc C x = true) (b : two G g dc C y = true) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    (h : LeakEq (leakY g dc C x) (leakY g dc C y)) : HK g C x y := by
  let _ := src G g C
  obtain ⟨Q, B, h⟩ := dm_number h
  have k : ∀ {x}, two G g dc C x = true → (Same0 g dc (.chain :: C) x x ∧ Ex0 g dc (.chain :: C) x x) ∧ relTwo G g dc C x = true ∧ tidy G g dc C x = true ∧
      (zs (CoreLeakView.run g x)).map (fun z => askOf (exS (.chain :: C) z)) = List.replicate x.length none := fun {x} h => by
    simp only [two, twoL, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h0, h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8, h9, _⟩ := h
    have o := fun y m (v : seen (.chain :: C) y.1.1 = true) => (h5 y m).resolve_left (by simp [v])
    refine ⟨⟨⟨rfl, fun y m z u v k w => (h0.2 y m z u).elim (by simp [v]) (· _ (words_C z ▸ w) rfl),
      by simpa only [RenOK, List.mem_eraseDups] using h0.1, h1, h2, MoveVerdicts.of_zip h3 fun y m => ⟨eqv_C (h4 y m) fun v => ok_noOr (o y m (seen_cv _ ▸ v)), o y m⟩⟩,
      MoveVerdicts.of_zip h3 fun y m v => (h6 y m).resolve_left (by simp [v])⟩, h8, h9,
      List.eq_replicate_iff.2 ⟨?_, List.forall_mem_map.2 fun z u => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 h7 z u)⟩⟩
    have := run_h g x.reverse; have := run_len g x.reverse; simp_all [zs]
  have e : ∀ {x}, Same0 g dc (.chain :: C) x x → tidy G g dc C x = true → let c := .chain :: C; let T := tX g dc x; let W := tTally (uBase0 g dc x x)
      All2 (fun d t => ∃ z, d = evS onA c (back G g (paths (T.map par)) z t.1)) (es onA c W) (pairs T) ∧ (∀ z ∈ T, seen c z = true → noOr z) ∧
      (∀ e, e ∈ kno onA c W ↔ e ∈ kno onA c T) ∧ leakNm onCoreOrd C (phi g dc x) dc = leakN onA c (lower onCoreOrd (phi g dc x) dc) := fun {x} a t => by
    intro c T W
    simp only [tidy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at t
    have O : ∀ u ∈ uBase0 g dc x x, seen c u.1 = true → ok0 _ u.1 = true := fun u m v =>
      let ⟨_, _, q⟩ := MoveVerdicts.mem a.ev _ (List.mem_map_of_mem m); (ok0_rn _).symm.trans (q.2 ((seen_rn _).trans v))
    have n : ∀ (l : List Ev) (t : AllowedLeakage.Tab), (∀ x ∈ t.out, nk x) → ∀ x ∈ (l.foldl (lowerEv onCoreOrd) t).out, nk x := fun l => by
      induction l with | nil => exact fun _ => id | cons e _ i => exact fun t p => i _ (nk_step p e)
    refine ⟨?_, fun z m v => (t.1.1.2 z m).resolve_left (by simp [c] at v; simp [v]), fun e => ⟨t.1.2 e, t.2 e⟩, (AllowedLeakage.leakN_eq ?_).symm⟩
    · rw [es_plain fun z m v => by obtain ⟨u, y, rfl⟩ := List.mem_map.1 m; have := O u y v; cases e : u.1 <;> simp [e, ok0, noOr] at this ⊢, t.1.1.1.1]
      have l := t.1.1.1.2; revert l; generalize paths _ = ps; generalize (CoreLeakView.run g x).t.out.reverse = Z; generalize pairs (tX g dc x) = P
      induction P generalizing Z with
      | nil => exact fun _ => .nil
      | cons _ _ i => cases Z with | nil => exact nofun | cons => exact fun l => .cons ⟨_, rfl⟩ (i _ (Nat.succ.inj l))
    · exact List.forall_mem_map.2 fun y m => ⟨n _ { d := dc } (fun _ q => nomatch q) _ (List.mem_reverse.1 (List.of_mem_zip m).1), trivial⟩
  obtain ⟨a, r, t, z⟩ := k a; obtain ⟨b, r', t', z'⟩ := k b
  obtain ⟨e1, e2, e3, e4⟩ := e a.1 t; obtain ⟨f1, f2, f3, f4⟩ := e b.1 t'
  replace h : DM Q (leakNm onCoreOrd C (phi g dc x) dc) (leakNm onCoreOrd C (phi g dc y) dc) := h
  rw [e4, f4] at h
  obtain ⟨R, _, d, _⟩ := dl_of_dm std_anc B h
  replace d : DL onA _ (tX g dc x) (tX g dc y) R _ := d.du e2 f2
  have pe := MoveVerdicts.map_eq.1 (MoveVerdicts.imp (MoveVerdicts.and (cov_ev d.b) (MoveVerdicts.flip (cov_ev d.symm.b))) fun _ _ _ _ q =>
    (Option.ext fun _ => ⟨par_half std_anc rfl (.head _) q.1, par_half std_anc rfl (.head _) q.2⟩ : par _ = par _))
  rw [← pe] at f1
  have bd : All2 (fun a b => DM R (evS onA (.chain :: C) a.1) (evS onA (.chain :: C) b.1)) (pairs (tX g dc x)) (pairs (tX g dc y)) := by
    have h := d.b.mono (S := R) fun _ _ _ _ h => h.1
    simp only [body, es_plain e2, es_plain f2] at h; exact all2_pairs (MoveVerdicts.unmap (dm_list h))
  have rm : RelM g C x y := fun c => by
    simp only [relTwo, ← pe, ← c, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at r r'
    generalize paths _ = ps at r r'
    have w : ∀ {P Z}, List.length P = List.length Z → (∀ y ∈ P.zip Z, (keyE G g C ps y).isSome = true ∧ seen (.chain :: C) y.1.1 = seen (.chain :: C) y.2.1) →
        All2 (fun t z => seen (.chain :: C) z.1 = true → seen (.chain :: C) t.1 = true ∧ DM (fun a k => (a, k) ∈ (P.zip Z).flatMap fun y => (keyE G g C ps y).getD [])
          (.cons (relD z.1) .nil) (kD (rule G ps) (idx g ps) t.1)) P Z := fun l h => MoveVerdicts.of_zip l fun y m v => by
      obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (h y m).1
      exact ⟨(h y m).2.trans v, (zip_dm ((if_pos v).symm.trans e)).mono fun _ _ _ _ u => List.mem_flatMap.2 ⟨y, m, by rw [e]; exact u⟩⟩
    refine ⟨_, ?_, MoveVerdicts.imp (MoveVerdicts.comp3 (w r.1.1 r.1.2) bd (w r'.1.1 r'.1.2)) fun _ _ _ _ ⟨_, _, p, q, p'⟩ v v' =>
      (dm_cons.1 (((p v).2.comp (kd_ev (by rwa [evS, evS, if_pos (p v).1, if_pos (p' v').1] at q))).comp (p' v').2.symm)).1⟩
    rintro _ _ _ _ ⟨k', ⟨k, m, u, e⟩, m'⟩ ⟨j', ⟨j, n, v, f⟩, n'⟩
    have z : ∀ {a a' b b'}, R (0, .rel a) (0, .rel a') → R (0, .rel b) (0, .rel b') → (a = b ↔ a' = b') := fun k k' => by
      simpa using d.B _ _ _ _ (d.pi _ _ k (by simp) (by simp)) (d.pi _ _ k' (by simp) (by simp))
    have sb : ∀ {l l' m m' : List Nat}, All2 (fun v v' => R (0, .rel v) (0, .rel v')) l l' → All2 (fun v v' => R (0, .rel v) (0, .rel v')) m m' → (l ⊆ m ↔ l' ⊆ m') := fun p q =>
      ⟨fun s a i => let ⟨_, i, x⟩ := MoveVerdicts.mem (MoveVerdicts.flip p) a i; let ⟨_, j, y⟩ := MoveVerdicts.mem q _ (s i); (z x y).1 rfl ▸ j,
       fun s a i => let ⟨_, i, x⟩ := MoveVerdicts.mem p a i; let ⟨_, j, y⟩ := MoveVerdicts.mem (MoveVerdicts.flip q) _ (s i); (z x y).2 rfl ▸ j⟩
    rw [r.2 _ m _ n, r'.2 _ m' _ n', sb u v, sb v u]; dsimp only; rw [e, f]
  obtain ⟨_, _, d⟩ := dl_to d (by
    simp only [body]
    refine dm_of_all2 (MoveVerdicts.imp (MoveVerdicts.comp3 (MoveVerdicts.flip e1) bd (MoveVerdicts.flip f1)) ?_)
    rintro _ _ _ _ ⟨⟨x, _⟩, ⟨y, _⟩, ⟨_, rfl⟩, p, _, rfl⟩
    have nn : ∀ z, ∃ u v, ev onA (.chain :: C) z = .cons u v ∨ seen (.chain :: C) z = false := fun z => by cases z <;> first | exact ⟨_, _, .inl rfl⟩ | exact ⟨.nil, .nil, .inr rfl⟩
    unfold evS at p ⊢; simp only [seen_back]; cases u : seen _ x <;> cases v : seen _ y <;> simp only [u, v, if_true, Bool.false_eq_true, if_false] at p ⊢
    · exact .nil
    · obtain ⟨_, _, e | e⟩ := nn y; rw [e] at p; cases p; cases e.symm.trans v
    · obtain ⟨_, _, e | e⟩ := nn x; rw [e] at p; cases p; cases e.symm.trans u
    · exact mv_ev p) e3 f3
  exact hk_of_R D a.1 b.1 hb d rm a.2 b.2 (by rw [z, z', show x.length = y.length by simpa using congrArg List.length hb])
end LedgerRules.Priv.TallyMatch.IndexedForms
#print axioms LedgerRules.Priv.TallyMatch.IndexedForms.hk_two
