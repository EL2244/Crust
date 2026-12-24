import Cost.Proof.Range.Places
/-! # The small needs in the simulation -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure pad loadPad loadPair storePair dig_size vec_size pad_size code_pair code_some code_of_sized wd_pad)
open Cost.Nilas.Core (table_put ev_put code_fst code_snd code_maybe ev_in sized_pair loadMod)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_ff ev_sf)
open Circuit Shape
variable {F : Form} {V : View F} {K : Keying V.G} {α β : Type} {X : Fixed K} {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' j j' b : ℕ}

theorem acts_test {p : Shown V.G → Prop} {d : ∀ K, Decidable (p K)} {m m' : RangeKeys.Sim V.G α} (h : ∀ s w, desk' X s w → Ev lib (pair v w) (p s.1) (sized b) c n)
    (h' : Acts X v m r c' n' j) (h'' : Acts X v m' r c'' n' j) : Acts X v (get >>= fun K => @ite _ (p K) (d K) m m') r (.ite c c' c'') (n + n' + 1) j := fun s w i u => by
  rw [lift_get, apply_ite (lift' · s)]
  exact (ex_if (h s w u.1) (fun _ => h' s w i u) fun _ => h'' s w i u).mono (fun _ _ => id) (by omega)
theorem toll_over' (g n : ℕ) : toll g n + 15 * n + 2 ^ 14 ≤ toll (3 * g + 2 ^ 14) n := by
  have : n < 1088 * (n / 1088 + 1) := by omega
  unfold toll; generalize n / 1088 = k at *; nlinarith
theorem acts_hash (x : Bytes) : Acts X (code (0, x)) (signer (.hash x)) asCode (.comp (.pair (.comp .ask .fst) .snd) (.pair (.comp (.pair (.num 0) .id) .fst) .snd))
    (toll X.γ (code x).size + (code x).size + 20) 0 :=
  ((acts_signer (X := X) (.hash x)).up (v := code (0, x)) (.pair (.num 0) .id) rfl).mono (fun _ _ p => p.1) (by
    change 1 + 1 + 1 + (1 + (code x).size + 1 + toll X.γ (code x).size + 6) + 5 ≤ _; omega) le_rfl
variable [Roomy F]
/-- On the code of (a label, an opening). -/
theorem answer_made' : Made 1300 fun c => ∀ (X : Fixed K) e op, Acts X (code (e, op)) (answerG e op) asCode c (126 * X.γ + 71000) 0 := by
  apply Exists.intro
  refine ⟨fun X e op s w i u => ?_, ?_⟩
  · have l := label_size' e; have l' := op_size' op
    have miss := ((acts_cm (X := X) e op).up (v := code (e, op)) (.pair (.num 1) (.pair (.num 0) .id)) rfl).bind
      (f := fun d => own (.pad e d) >>= fun x : Cover V.G => pure (d, x)) fun d => by
      have z := (Acts.from (x := ()) (r := fun _ t => t = pair (num 1) (code (2, e, d.a))) (v := pair (code (e, op)) d.w)
        (c := .pair (.num 1) (.pair (.num 2) (.pair (.comp .fst .fst) .snd))) (n := 12) ⟨_, _, rfl, by rw [d.ok]; rfl, by decide⟩
        fun _ p => by rw [p]; exact acts_pad (X := X) e d.a).bind (f := fun x : Cover V.G => pure (d.a, x)) fun x =>
          acts_pure (code_pair (ev_sf d.ok) (ev_snd x.ok))
      exact z
    have look : Ev lib (pair (code (e, op)) w) (cellOf s (e, op)) (maybe asCode) (ap .get (.comp .fst .snd) (.comp K.c .fst)) 68000 :=
      (code_maybe ((ev_in (r := fun _ z => z = w.fst) (x := ()) (.comp .fst .snd) 3 rfl rfl).op .get (z := cellOf s (e, op)) (r'' := asCode) (k := 2000) (ev_up (K.ev (e, op)))
        fun _ _ a b => by subst a b; exact ⟨u.1.2.1.1 (e, op), Nat.mul_le_mul_left 2 (K.small _)⟩)).le (by decide)
    have e₁ : lift' (answerG e op) s = (cellOf s (e, op)).elim (lift' (own (.cm e op) >>= fun d : Dig => own (.pad e d) >>= fun x : Cover V.G => pure (d, x)) s) fun x => pure (x, s) := by
      rw [answerG, lift_get, cellOf]
      cases h : (s.1 e).filter (·.1 = op) with
      | none => rfl
      | some y =>
        have := u.1.2.1.2.2.1 e fun z => by rw [z] at h; cases h
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 this
        dsimp only
        rw [lift_map, own, lift_low]
        change _ <$> _ <$> (s.2 (.sealed e)).elim _ _ = _
        rw [ho]; rfl
    rw [e₁]
    exact (ex_opt (r' := fun (y : (Dig × Cover V.G) × Both V) z => asCode y.1 z.fst ∧ At X (i + 0) y.2 z.snd ∧ (0 = 0 → y.2.1 = s.1))
      (fun o : Option (Dig × Cover V.G) => o.elim (lift' (own (.cm e op) >>= fun d : Dig => own (.pad e d) >>= fun x : Cover V.G => pure (d, x)) s) fun x => pure (x, s))
      look (fun _ => miss s w i u) (c'' := .pair .snd (.comp .snd .fst)) (m'' := 5)
      fun y _ => Nilas.ex_pure (x := (y.a, s)) ⟨pair y.w w, 5, rfl, ⟨y.ok, u, fun _ => rfl⟩, le_rfl⟩).mono (fun _ _ => id) (by rw [Nat.size_one, Nat.size_zero]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem test_made : Made 7100 fun c => ∀ (X : Fixed K) τ e op, Acts X (code (e, op)) (simulated X.E X.A τ (.test e op)) (asCode : Rep (Option (Dig × Cover V.G))) c (126 * X.γ + 80000) 0 := by
  apply Exists.intro
  refine ⟨fun X τ e op => ?_, ?_⟩
  · have lab := ev_in (E := lib) (v := code (e, op)) (r := asCode) (x := e) .fst 1 rfl rfl
    have yes := (answer_made'.spec X e op).map (f := some) fun z => code_some (ev_snd z.ok)
    have no := acts_pure (X := X) (ev_in (E := lib) (v := code (e, op)) (r := asCode) (x := (none : Option (Dig × Cover V.G))) (.num 0) 1 rfl rfl)
    have one := acts_test (p := fun K => e.2.1 ∈ V.C ∨ (K e).map (·.1) = some op) (d := fun _ => inferInstance) (fun s w d => by
      have a : Ev lib (pair (code (e, op)) w) ((s.1 e).map (·.1) = some op) (sized 2) _ _ := (ev_shown lab d).keep fun t ht => by
        have sz : t.snd.fst.size ≤ 430 := by rw [ht]; cases s.1 e; exacts [(by decide : (num 0).size ≤ 430), op_size' _]
        refine Ev.le (c := ap .eq (.comp .fst (.comp .snd .snd)) (.comp .snd (.comp .fst .fst))) ⟨num (if t.snd.fst = code op then 1 else 0),
          5 + 5 + 1 + (t.snd.fst.size + (code op).size) + 1, rfl, ⟨?_, by split_ifs <;> decide⟩, le_rfl⟩ (show _ ≤ 900 by have := op_size' op; omega)
        rw [ht]
        cases s.1 e with
        | none => exact congrArg num ((if_neg (by rw [code_listed, List.ofFn_succ]; nofun)).trans (if_neg nofun).symm)
        | some y =>
          by_cases z : y.1 = op
          · exact congrArg num ((if_pos (congrArg code z)).trans (if_pos (congrArg some z)).symm)
          · exact congrArg num ((if_neg fun u => z (code_inj u)).trans (if_neg fun u => z (Option.some.inj u)).symm)
      have z := ev_or (ev_up (u := w) (ev_bad (V := V) lab)) a
      exact z) (yes.le (show _ ≤ 126 * X.γ + 71100 by omega) le_rfl) (no.le (by omega) le_rfl)
    exact one.le (by omega) le_rfl
  · exact Sized.out.trans (by decide +kernel)
omit [Roomy F] in
theorem through_parts (E : Fin V.G.f ↪ Party V.G) (u : Fin V.G.f → Dealt) (l) :
    RangeKeys.through E 0 u l = (RangeKeys.through E 0 (fun n => (u n).1) l, RangeKeys.through E 0 (fun n => (u n).2) l) := by
  simp only [through_eq, smul_zero, zero_add]; exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
theorem points_need : Made 4000 fun c => ∀ (X : Fixed K) τ e, Acts X (code e) (simulated X.E X.A τ (.points e)) (asCode : Rep (Party V.G → Dealt)) c 21000000000 0 := by
  have hN := (ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun X τ e => ?_, ?_⟩
  · change Acts X _ (RangeKeys.through X.E 0 <$> own (.points e)) _ _ _ _
    rw [← bind_pure_comp]
    have one := (acts_points (X := X) e).bind (f := fun u => pure (RangeKeys.through X.E 0 u)) fun u => by
      have y := acts_desk (X := X) (v := pair (code e) u.w) (x := RangeKeys.through X.E 0 u.a) fun s w d => by
        have z := ev_store hN (evTable (E := lib) (v := pair (pair (code e) u.w) w) (N := 128) (hn := up_of hN _ _) (s := fun _ => asCode)
          (f := RangeKeys.through X.E 0 u.a) (m := 162000000) (h := fun l => by
            let v := pair (pair (pair (code e) u.w) w) l.w
            have a := evAfter (v := v) (c' := .pair .snd (.comp .snd .fst)) (k := 5) (ev_weights (ev_id (r := asCode) l.ok.1) d) rfl
            have b := ev_in (E := lib) (v := v) (.comp .snd (.comp .fst .fst)) 5 rfl u.ok
            have x₁ := (ev_lin (le_refl 17) (by decide) few a (ev_in (.num 0) 1 rfl (nums_zero _)) (ev_ops b)).comp fun t p => (storeNums 17 17 le_rfl (by decide)).spec lib _ t p
            have x₂ := (ev_lin (N := 1280) le_rfl (by decide) few a (ev_in (.num 0) 1 rfl (nums_zero _)) (ev_vecs b)).comp fun t p =>
              (storeNums (5 * 256) 1280 le_rfl (by decide)).spec lib _ t p
            rw [through_parts]
            exact (code_pair x₁ x₂).le (by decide)))
        exact z
      exact y
    exact one.le (by decide +kernel) le_rfl
  · exact Sized.out.trans (by decide +kernel)
theorem spare_need : Made 212000 fun c => ∀ (X : Fixed K) τ e l, Acts X (code (e, l)) (simulated X.E X.A τ (.spare e l))
    (fun (x : Dealt × Pair × RangeKeys.Op) w => w = code x ∧ Little 24 x.2.1) c 4000000000 1 := by
  apply Exists.intro
  refine ⟨fun X τ e l => ?_, ?_⟩
  · have one := ((reveal_made.spec X e).up (v := code (e, l)) .fst rfl).bind (f := fun _ => opShare X.E e l >>= fun a => vecShare X.E e l >>= fun b =>
        own (.vec e) >>= fun x : Pair => get >>= fun K => pure ((a, b), x, (K e).elim 0 (·.1))) fun t => by
      have y := ((opShare_made.spec X e l).up (v := pair (code (e, l)) t.w) .fst rfl).bind (f := fun a => vecShare X.E e l >>= fun b =>
          own (.vec e) >>= fun x : Pair => get >>= fun K => pure ((a, b), x, (K e).elim 0 (·.1))) fun a => by
        have y := ((vecShare_made.spec X e l).up (v := pair (pair (code (e, l)) t.w) a.w) (.comp .fst .fst) rfl).bind (f := fun b =>
            own (.vec e) >>= fun x : Pair => get >>= fun K => pure ((a.a, b), x, (K e).elim 0 (·.1))) fun b => by
          have y := ((acts_vec (X := X) e).up (v := pair (pair (pair (code (e, l)) t.w) a.w) b.w) (.comp .fst (.comp .fst (.comp .fst .fst))) rfl).bind
            (f := fun x : Pair => get >>= fun K => pure ((a.a, b.a), x, (K e).elim 0 (·.1))) fun x => by
            let v := pair (pair (pair (pair (code (e, l)) t.w) a.w) b.w) x.w
            have y := acts_read (X := X) (v := v) (f := fun K => ((a.a, b.a), x.a, (K e).elim 0 (·.1))) (r := fun y w => w = code y ∧ Little 24 y.2.1) fun s w d => by
              have p₁ := (ev_in (E := lib) (v := pair v w) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 rfl a.ok).comp fun t p => (storeNums 17 17 le_rfl (by decide)).spec lib _ t p
              have p₂ := (ev_in (E := lib) (v := pair v w) (.comp .snd (.comp .fst .fst)) 5 rfl b.ok).comp fun t p => (storeNums (5 * 256) 1280 le_rfl (by decide)).spec lib _ t p
              have p₃ := ev_in (E := lib) (v := pair v w) (r := asCode) (x := x.a) (.comp .snd .fst) 3 rfl x.ok.1
              have p₄ := (ev_code (ev_shown (ev_in (v := v) (r := asCode) (x := e) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl rfl) d)
                (shownOp_made.spec lib _)).comp fun t p => (storeNums 17 17 le_rfl (by decide)).spec lib _ t p
              exact (code_pair (code_pair p₁ p₂) (code_pair p₃ p₄)).as fun _ p => ⟨p, x.ok.2⟩
            exact y
          exact y
        exact y
      exact y
    exact one.le (by decide) le_rfl
  · exact Sized.out.trans (by decide +kernel)
/-- A call of `H` by a program on `H` alone goes to the one signer. -/
def viaSigner (g : ℕ) : (x : (bare g).Q) → Unit → LowP V ((bare g).R x × Unit)
  | .inl y, _ => (·, ()) <$> call (R := LowsAt V.G) (.inl (.hash y)) | .inr e, _ => e.elim
omit [Roomy F] in
theorem tag_hosts : Hosts lib 0 (bare (3 * X.γ + 2 ^ 14)).port (J X) (fun _ _ _ => True) (viaSigner (V := V) _) (.pair (.comp .ask (.pair (.num 0) .fst)) .snd) where
  pass _ _ _ h := nomatch h
  call x v s t k e _ := by
    obtain rfl : v = code x := Sum.inl.inj e
    obtain y | z := x
    · refine Sim.ask (J := J X) (x := .inl (.hash y)) rfl fun a u p => Sim.ret ⟨p.1, 0, trivial, ?_⟩
      have := toll_over' X.γ (1 + (code y).size + 1); have := toll_mono X.γ (show (code y).size ≤ 1 + (code y).size + 1 by omega)
      change 1 + 1 + 1 + (1 + (1 + (code y).size + 1) + 1) + 1 + 1 + 1 + 1 + (0 + toll X.γ (code y).size) + 0 ≤ (bare _).toll (1 + (code y).size + 1) + k
      rw [bare_toll]; omega
    · exact z.elim
theorem sign_need {F : Form} [Fine F] {K : Keying F.view.G} : Made 53000 fun c => ∀ (X : Fixed K) (k : Ring F) τ W (y : Party F.G × Bytes) s w i, table keyPair k X.keys → (code y.2).size ≤ W → At X i s w →
    Ex lib 0 (J X) (pair (code y) w) (simHost X.E τ X.A k (.inr y) s) (fun (z : Option Sig × Both F.view) t => sized (2 ^ 16) z.1 t.fst ∧ At X i z.2 t.snd) c
      (signFee (3 * X.γ + 2 ^ 14) F.L W + 100) := by
  have hL := (Fine.out (F := F)).2.2.2.2.2.2.2.2.1
  refine ⟨.pair (.comp .fst (.comp (.serve (signCode F.L hL).code (.pair (.comp .ask (.pair (.num 0) .fst)) .snd))
    (.pair (.pair (.comp .snd (ap .get (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))) (.comp .fst .fst))) (.comp .snd .fst)) (.num 0)))) .snd,
    fun X k τ W y s w i hk hW u => ?_, Sized.out.trans (by decide +kernel)⟩
  have kk := (u.1.2.2.2.2.2.1 ▸ hk : table keyPair k w.snd.snd.snd.snd.fst) y.1; have sz := size_party y.1
  have e : simHost X.E τ X.A k (.inr y) s = (fun r => (r.1, s)) <$>
      (Stock.sign (bare (3 * X.γ + 2 ^ 14)).hash 55 F.L (k y.1).2.1 (k y.1).2.2 y.2).serve (viaSigner (V := F.view) _) () := by
    have a : Stock.sign (bare (3 * X.γ + 2 ^ 14)).hash 55 F.L (k y.1).2.1 (k y.1).2.2 y.2 = ((stock F.L).sign (k y.1).2 y.2).via (bare _).hash :=
      ((Common.via_sign' ..).trans (congrArg (Stock.sign · 55 F.L _ _ _) (funext fun y => Common.via_call ..))).symm
    have b (σ : Type) (s : σ) (p : P (Option Sig)) : p.serve (fun x (s : σ) => (·, s) <$> call (R := LowsAt F.G) (.inl (.hash x))) s =
        (·, s) <$> p.via fun x => call (R := LowsAt F.G) (.inl (.hash x)) := Common.serve_still ..
    let p : P (Option Sig) := (stock F.L).sign (k y.1).2 y.2
    have one : (p.via (bare (3 * X.γ + 2 ^ 14)).hash).serve (viaSigner (V := F.view) _) () = (·, ()) <$> p.via fun x => call (R := LowsAt F.G) (.inl (.hash x)) :=
      (Common.serve_via ..).trans (b Unit () p)
    have two : (p.via fun x => (call (Sum.inl (ShortLived.Move.hash x : ToSigner F.G)) : Lower F.G Out)).serve held s.2 =
        (·, s.2) <$> p.via fun x => call (R := LowsAt F.G) (.inl (.hash x)) := (Common.serve_via ..).trans (b _ s.2 p)
    rw [a]
    refine .trans ?_ (congrArg (fun z : LowP F.view (Option Sig × Unit) => (fun r => (r.1, s)) <$> z) one).symm
    change (fun r => (r.1.1, r.1.2, r.2)) <$> ((·, s.1) <$> p.via _).serve held s.2 = _
    rw [Common.serve_map, two]
    simp only [Functor.map_map]
  rw [e]
  have one := Sim.serve (tag_hosts (X := X)) ((signCode F.L hL).spec _ W (k y.1).2 y.2 kk.2 hW).out () (num 0) 0 0 trivial
  refine ⟨?_⟩
  have r₁ : run lib (.pair (.pair (.comp .snd (ap .get (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))) (.comp .fst .fst))) (.comp .snd .fst)) (.num 0))
      (pair (code y) w) = pure (pair (pair (code (k y.1).2) (code y.2)) (num 0), 11 + 3 + 1 + 2 * (code y.1).size + 1 + 1 + 1 + 3 + 1 + 1 + 1) := by
    have : (w.snd.snd.snd.snd.fst.get (code y.1).path).snd = code (k y.1).2 := by rw [kk.1]; rfl
    rw [← this]; rfl
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run lib (.pair (.pair _ _) (.num 0)) _) _) _) _)
  rw [r₁]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run lib (.serve _ _) _) _) _) _)
  rw [run_serve]
  refine ((((one.maps _ _).right' _).right' _).right' _).mono ?_
  rintro _ _ g ⟨_, ⟨_, ⟨_, ⟨a, z, ⟨j, k', ⟨p, p'⟩, -, p''⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  exact ⟨⟨p, u⟩, by simp only at *; omega⟩
end Cost.Range
