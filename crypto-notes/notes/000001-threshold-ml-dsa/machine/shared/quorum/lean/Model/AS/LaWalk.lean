import Model.AS.LaSafe
import Model.SKC.Label
/-! The parties with labels keep the public facts; where shares of seeds leave. -/
namespace E2E.AS
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AL E2E.AD
open E2E.SKC (TK Lb Fixed label isR)
open E2E.SKC.W (WI FR encO preFix fixCall_some fixCall_of)
open E2E.PC (Along Seeds Wr along_all wr_ctrl seeds_askOut seeds_coordinator seeds_keygenPost seeds_batchPost seeds_lastEcho seeds_liftV seeds_fail seeds_first seeds_online)
variable {E : Env} {nC : Nat} {cap : Caps} {α β : Type}

abbrev CL := (CmdA ⊕ Nat × Y) ⊕ TK
abbrev SL := ((Setup × World) × Lb) × TieTab
/-- The Sum that a command names. -/
noncomputable def names (s : (Setup × World) × Lb) : CL → Option (Nat × Rid × Vec)
  | .inl (.inl (.c q)) => (preFix s.1.2 q).map fun y => (y.1, encO (s.2 y.1), y.2.2)
  | _ => none
noncomputable def frAfter (fr : FR) : Option (Nat × Rid × Vec) → FR | some y => fixed fr y.1 y.2.1 y.2.2 | none => fr
noncomputable def ctrlG (cap : Caps) (E : Env) (s : SL × FR) (q : CL) : Prog VQA VAA ((AnsA ⊕ VB) × (SL × FR)) :=
  (ctrlL cap E s.1 q).map fun r => (r.1, (r.2, frAfter s.2 (names s.1.1 q)))
structure InvL (E : Env) (nC : Nat) (cap : Caps) (z : Setup × World) (lb : Lb) (fr : FR) (g : VHA) : Prop where
  inv : InvA E nC cap z g
  wi : WI z.1 z.2 (flat g) [] fr
  wr : Wr z.2
  lab : ∀ n r d, fr n = some (r, d) → r = encO (lb n)
theorem even_of {U s h} (I : P.Inv U E s h cap) (l : Level U s) : Even U s := by
  rintro n i Q cs ⟨t, ns, a, b, rfl⟩ k c d e
  refine ⟨_, ((I.1.procs t Q a).run n ns b).1, fun j m => ?_⟩
  obtain ⟨Q', q1, ns', cs', q2, q3, q4, q5⟩ := l Q (List.mem_of_getElem? a) n ns cs (fun _ _ _ x y => by
    cases b.symm.trans x; cases ((I.1.procs t Q a).run n ns b).1.symm.trans y; exact c) b k d e j m
  obtain ⟨t', q1⟩ := List.getElem?_of_mem q1
  have lt : (cs.take 23).length = 23 := by rw [List.length_take]; omega
  exact ⟨Q', cs', ⟨t', ns', q1, q2, q3⟩, q4, lt ▸ q5.length_le, by
    rw [PA.getD_prefix q5 (by omega), PA.getD_prefix (List.take_prefix 23 cs) (by omega)]⟩
theorem safe_map {T : Prog VQA VAA α} {f : α → β} {g P} (H : SafeA .one E nC cap T g fun x => P (f x)) :
    SafeA .one E nC cap (T.map f) g P := H.bind fun _ _ y => y
theorem safe_G (s : SL × FR) (g : VHA) (q : CL) (I : InvL E nC cap s.1.1.1 s.1.1.2 s.2 g) :
    SafeA .one E nC cap (ctrlG cap E s q) g fun r g' => InvL E nC cap r.2.1.1.1 r.2.1.1.2 r.2.2 g' := by
  obtain ⟨⟨⟨z, lb⟩, tab⟩, fr⟩ := s
  dsimp only at I
  rcases q with (q | e) | c
  · simp only [ctrlG, ctrlL, ctrlB]
    split
    · exact fun b _ => b.elim
    rename_i lv
    refine safe_map (safe_map (safe_map ?_))
    show SafeA _ _ _ _ _ _ fun (r : AnsA × Setup × World) g' => InvL E nC cap r.2 lb (frAfter fr (names (z, lb) (.inl (.inl q)))) g'
    cases q with
    | corrupt D i =>
      have ev := even_of I.inv.inv (byContradiction fun y => lv ⟨trivial, y⟩)
      exact (safe_cor I.inv D i).mono fun r g' y => ⟨y.1, by rw [y.2.1, y.2.2]; exact wi_corruption I.inv.inv I.wi ev,
        by rw [y.2.1]; exact I.wr, I.lab⟩
    | c x =>
      have go : ∀ fr', Along (ctrl z.1 cap E false z.2 x) (flat g) (SKC.W.KW z.1 [] fr') → (Barred z.1 z.2 x → fr' = fr) →
          (∀ n r d, fr' n = some (r, d) → r = encO (lb n)) →
          SafeA .one E nC cap (ctrlA cap E false z (.c x)) g fun r g' => InvL E nC cap r.2 lb fr' g' := fun fr' a b c =>
        (safe_cmd (Q := fun s h => WI z.1 s h [] fr' ∧ Wr s) I.inv x (along_all a (wr_ctrl _ cap E false I.wr x))
          fun y => ⟨b y ▸ I.wi, I.wr⟩).mono fun r g' y => ⟨y.1, y.2.1 ▸ y.2.2.1, y.2.2.2, c⟩
      simp only [names]
      cases h2 : preFix z.2 x with
      | none => exact go fr (plain_ok I.inv.inv I.wi x fun _ _ e => by subst e; exact h2).1 (fun _ => rfl) I.lab
      | some y =>
        obtain ⟨n, r, d⟩ := y
        obtain ⟨u, y, rfl⟩ : ∃ u y, x = .reply u y := by cases x <;> first | exact ⟨_, _, rfl⟩ | cases h2
        refine go _ (fix_ok I.inv.inv I.wi h2 (encO (lb n))).2.2.2.2 (fun y => y.elim) fun m r' d' e => ?_
        have e : fixed fr n (encO (lb n)) d m = some (r', d') := e
        unfold fixed at e; split at e
        · by_cases c : m = n
          · subst c; rw [PA.upd_self] at e; cases e; rfl
          · rw [PA.upd_ne _ _ c] at e; exact I.lab m r' d' e
        · exact I.lab m r' d' e
  · simp only [ctrlG, ctrlL, ctrlB]
    split
    · exact fun b _ => b.elim
    rename_i nf
    refine ⟨I.inv, I.wi, I.wr, fun n r d y => ?_⟩
    have ne : n ≠ e.1 := fun q => nf (q ▸ ((pubL I.inv.inv I.wi).fix n r d y).1)
    rw [I.lab n r d y]
    show encO (lb n) = encO (label lb e.1 e.2 n)
    unfold label; split
    · rw [PA.upd_ne _ _ ne]
    · rfl
  · exact fun _ _ => I

def SeedsA (N : Nat → Prop) : Prog VQA VAA α → Prop
  | .ret _ => True
  | .ask q k => (∀ n, Seed q n → N n) ∧ ∀ a, SeedsA N (k a)
  | .coin _ k => ∀ b, SeedsA N (k b)
variable {N : Nat → Prop}
theorem seeds_lift {T : Prog VQ VA α} (M) (f : α → β) (h : Seeds N T) : SeedsA N ((liftA M T).map f) := by
  induction T with
  | ret => trivial
  | coin d k ih => exact fun b => ih b (h b)
  | ask q k ih =>
    unfold liftA
    exact And.intro (fun n ⟨i, _, e⟩ => h.1 n ⟨i, by cases e; rfl⟩) fun a => by
      cases a with
      | a y => exact ih y (h.2 y)
      | opened => exact fun b => b.elim
theorem seeds_plain (U : Setup) (s : World) (q : Cmd) (hq : preFix s q = none) : Seeds N (ctrl1 U cap E false s q) := by
  have o : ∀ {x} {k : RunOut → CP}, (∀ n i w, x ≠ .form n i w) → (∀ v, Seeds N (k v)) → Seeds N (askOut x k) := fun a =>
    seeds_askOut fun _ ⟨_, e⟩ => a _ _ _ e
  unfold ctrl1; split
  · trivial
  cases q with
  | hash x => exact (seeds_liftV _).bind fun _ => trivial
  | peek hd name ns i link known =>
    simp only [ctrl, preview]
    repeat' split
    all_goals first | trivial | exact o nofun fun _ => trivial | exact seeds_fail |
      exact ⟨fun _ ⟨_, e⟩ => (nomatch e), fun _ => o nofun fun _ => trivial⟩
  | reply t x =>
    simp only [ctrl]; split
    · split
      · exact o nofun fun _ => seeds_coordinator
      · rename_i P hP _ _ _ n ns cs hd hr hc
        split
        · rename_i hk
          exact seeds_keygenPost fun l f => by cases (fixCall_of hP hd hr hc hk l f).symm.trans hq
        · exact seeds_batchPost
        · exact seeds_lastEcho
      · trivial
    · trivial
  | _ =>
    simp only [ctrl]
    repeat' split
    all_goals first | trivial | exact seeds_first | exact seeds_online | exact o nofun fun _ => seeds_coordinator
/-- A command that names a Sum starts with the share of the seed. -/
theorem seeds_fix (z : Setup × World) {q n r d} (e : preFix z.2 q = some (n, r, d)) :
    SeedsA (· = n) (ctrlA cap E false z (.c q)) ∧ ∃ i M k, ctrlA cap E false z (.c q) = .ask (.q (.form n i .seed) M) k := by
  obtain ⟨t, x, rfl⟩ : ∃ u y, q = .reply u y := by cases q <;> first | exact ⟨_, _, rfl⟩ | cases e
  obtain ⟨P, n', ns, cs, hP, hd, hr, hc, hk, l, f, y⟩ := fixCall_some e
  cases y
  have c : ctrl1 z.1 cap E false z.2 (.reply t x) = keygenPost z.1 E z.2 t P n ns cs x := by
    rw [ctrl1, if_neg (show ¬ Barred z.1 z.2 _ from id)]; simp only [ctrl, hP, hd, hr, hc, hk]
  simp only [ctrlA, c]
  refine ⟨seeds_lift _ _ (seeds_keygenPost fun _ _ => rfl), P.i, ?_⟩
  unfold keygenPost
  dsimp only
  rw [if_pos l, if_neg (not_not_intro f), askVec, liftA, Prog.map, Prog.bind]
  exact ⟨_, _, rfl⟩

end E2E.AS
