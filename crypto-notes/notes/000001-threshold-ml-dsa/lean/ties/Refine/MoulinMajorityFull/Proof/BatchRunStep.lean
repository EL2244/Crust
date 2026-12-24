import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.KeyRunOnRoundsGen
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open Classical Finset
variable {G : Setup} {Self S β γ : Type}

theorem earlyP_send_run (p : Role G S) (s : Outgoing G (PartyState G)) (κ : Broadcast G → (Party G → Vals) → PreCommit G β) (σ : S) :
    (earlyP p (.send s κ)).run σ = (sendAfter p (s.body (p.own σ)) s.echo s.lists s.spread s.step).run σ >>= fun v =>
      match v.1 with | .last m => pure (.last m, v.2) | .done (r, l) => (earlyP p (κ r l)).run v.2 := by
  simp only [earlyP, sendAfter, StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc]
  congr 1
  funext v
  rcases v with ⟨_ | ⟨r, l⟩, σ'⟩ <;> simp [StateT.run_bind, StateT.run_pure]

theorem run_loop3_unfold {P : Type} (I : batch.Preparing P) (a : batch.Circuit) (b : P) (c : program.Program) (r : Usize)
    (s : core.result.Result Unit End) :
    batch.Circuit.run_loop3 I a b c r s = (batch.Circuit.run_loop3.body I a b c r s >>= fun cf =>
      match cf with
      | .cont (a', b', c', r', s') => batch.Circuit.run_loop3 I a' b' c' r' s'
      | .done x => ok x) := by
  conv_lhs => unfold batch.Circuit.run_loop3; rw [loop]
  show Std.bind _ _ = Std.bind _ _
  congr 1
  funext x
  rcases x with ⟨a', b', c', r', s'⟩ | x
  · simp only [batch.Circuit.run_loop3]
  · rfl

theorem run_loop3_err {P : Type} (I : batch.Preparing P) (a : batch.Circuit) (b : P) (c : program.Program) (r : Usize)
    (e : End) : batch.Circuit.run_loop3 I a b c r (.Err e) = ok (a, b, c, .Err e) := by
  rw [run_loop3_unfold]
  unfold batch.Circuit.run_loop3.body
  have : (core.result.Result.Err e : core.result.Result Unit End).is_ok = ok false := rfl
  split <;> simp [this]

theorem add_one_bind {α : Type} (k : Usize) (hk : k.val < 1000) (f : Usize → Result α) (x : α) (hf : ∀ r, f r = ok x) :
    (k + 1#usize >>= f) = ok x := by
  obtain ⟨r, e, -⟩ := spec_imp_exists (show (k + 1#usize : Result Usize) ⦃ r => r.val = k.val + 1 ⦄ by step*)
  rw [e, bind_tc_ok, hf]

variable [X : MoulinMajority.Rust.Ext]

theorem show_step_law {I : prep.Running Self} {line : Self → Line} {p : Role G S} {At : ℕ → Self → S → Prop}
    {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {wordOf : S → Vals} {DyAt : S → (ℕ → Fq) → Prop} {rOf : S → Broadcast G}
    {member : Bool} (hS : ShowLaw I line p At t i member wordOf DyAt rOf)
    {R : β → γ → Prop} {a : Affine → Fp} {plain kept : Array Fp} {pts : Bool → ℕ → Fp}
    (hp : pts false = rd' plain) (hk : pts true = rd' kept)
    {x : Self} {s : S} {n : ℕ} (hx : At n x s) (ho : p.own s = o) (hn5 : 5 ≤ n) (hn10 : n ≤ 10)
    {m m' : Prog} {c' : program.Program} (hc' : Prog.Is c' m') {Q Q' : Ys → Program Fp γ}
    {e : PreCommit G (β × List OpenedRelation × ℕ)} (hA : ShowsAt t i o R a plain kept Q e m n)
    (hs : ∀ ys, Prog.Steps pts ys m m' [Q ys] [Q' ys]) (hq : ∀ ys, (Q ys).Flies)
    (hg : m'.landed = m.landed ∧ m'.values = m.values)
    (hfol : member = true → i ∈ t.dealers → m'.follows = false) (hfl : t.rounds.getD (n - 1) [] = [.sum t.dealers [(false, m'.waiting)]])
    {δ Lz : Type} {line' : Lz → Line} {Rf : core.result.Result δ End → Lz → Last (β × List OpenedRelation × ℕ) × S → Prop}
    {F : core.result.Result Unit End × (Self × program.Program) → Result (core.result.Result δ End × Lz)}
    (hok : ∀ x' c'' s' e' (sums : List Fp), At (n + 1) x' s' → p.own s' = o → wordOf s' = wordOf s → (∀ dy, DyAt s dy → DyAt s' dy) →
      rOf s' = rOf s →
      sums.length = m'.waiting → Prog.Is c'' (m'.land sums) → Ext c' c'' →
      ShowsAt t i o R a plain kept Q' e' (m'.land sums) (n + 1) →
      Meets X.toTables line' endKind (F (.Ok (), (x', c''))) ((earlyP p e').run s') (line x') Rf)
    (herr : ∀ err z, ∃ L', F (.Err err, z) = ok (.Err err, L') ∧ line' L' = line z.1) :
    Meets X.toTables line' endKind (prep.reveal I x c' >>= F) ((earlyP p e).run s) (line x) Rf := by
  obtain ⟨hsf, hlen, hland, hagree⟩ := hA
  have hc0 : ∀ ys, (m.board ys).length = m.count := fun ys => by simp [Prog.board, Prog.count]
  have hl' : m'.landed = m.count := hg.1.trans hland
  have hpath : m'.path = m.path := path_of_values hg.2
  have hwait : ∀ ys, (m'.boarding ys).length = m'.waiting := fun ys =>
    boarding_length ys (by rw [hg.1, hg.2, hland, hlen])
  obtain ⟨seen0, hA0, -⟩ := hagree 0
  obtain ⟨sent, κ, he, hsum, -⟩ := shows_send t i o hp hk hA0 (hs _) (hq _) hl' (hc0 _)
  subst he
  rcases sent with ⟨body, echo, lists, spread, step⟩
  obtain ⟨hbody, hecho, hlists, hspread, hstep, hrest⟩ := hsf
  simp only at hecho hlists hspread hstep hbody hsum
  subst hecho hlists hspread hstep
  have hb : body (p.own s) = showBody t i (p.own s) n m' := by
    rw [ho, hbody o, hsum, paddedC_vals, hwait, showBody, hpath]
    congr 2
    funext j
    rw [rd_toArray]
  have hm := hS n x s c' m' hx hn5 hn10 hc' hfol (by rw [hg.1, hg.2, hland, hlen]) hfl (body (p.own s)) (fun _ => hb)
  rw [earlyP_send_run]
  refine meets_bind_gen hm ?_ ?_
  · rintro r ⟨z1, z2⟩ ⟨v1, σ'⟩ ⟨hAt, hr, y, hv, his, hext, hoo, hw, hd, hrr⟩
    subst hr
    simp only at hv hAt his hext hoo hw hd hrr
    subst hv
    simp only
    refine hok z1 z2 σ' (κ y.1 y.2) _ hAt (hoo.trans ho) hw hd hrr (by simp [landedSums]) his hext ?_
    have hb0 := (Prog.steps_one.1 (hs (m.path 0))).2.1
    have hcount : m.count ≤ m'.count := by
      have := congrArg List.length hb0.1
      simp only [Prog.board, List.length_map, List.length_append] at this
      simp only [Prog.count]; omega
    have hsl : (landedSums m'.waiting y.1).length = m'.waiting := by simp [landedSums]
    refine ⟨hrest _ _, ?_, ?_, fun v' => ?_⟩
    · show (m'.values ++ landedSums m'.waiting y.1).length = m'.claims.length
      rw [List.length_append, hsl]
      simp only [Prog.waiting, Prog.count, hg.2, hlen] at hcount ⊢
      omega
    · simp [Prog.land, Prog.count]
    · set sums := landedSums m'.waiting y.1 with hsums
      set w : ℕ → Fp := fun i => if i < sums.length then sums.getD i 0 else v' (i - sums.length) with hw'
      have hp' : (m'.land sums).path v' = m.path w := by rw [Prog.Round.land_path, hpath]
      obtain ⟨seen', hAg, hseen⟩ := hagree w
      obtain ⟨sent', κ', he', -, hk''⟩ := shows_send t i o hp hk hAg (hs _) (hq _) hl' (hc0 _)
      injection he' with _ hκ
      subst hκ
      have hr : ∀ j < (m'.boarding (m.path w)).length, (y.1.sum j).1 = m.path w (m.count + j) := by
        intro j hj
        rw [hwait] at hj
        have hj' : j < sums.length := by rw [hsl]; exact hj
        simp only [Prog.path, hlen, show ¬ (m.count + j < m.count) by omega, if_false, Nat.add_sub_cancel_left, hw',
          hsums, landedSums]
        simp [List.getD_eq_getElem?_getD, hj]
      refine ⟨_, by rw [hp']; exact hk'' y.1 y.2 hr, ?_⟩
      have hb := (Prog.steps_one.1 (hs (m.path w))).2.1
      rw [hp', seen_eq_board]
      show _ = (m'.board (m.path w)).zip (m'.values ++ sums)
      rw [hb.1, hg.2, List.zip_append (by rw [hc0, hlen]), ← seen_eq_board, ← hseen, Array.toList_append, Array.toList_zip,
        toList_tab, hwait]
      congr 2
      · simp only [lowC, Array.toList_map, Array.toList_zip]
        generalize (masksAt pts (Q (m.path w)).first m.taken).1 = ms
        generalize (Q (m.path w)).first = cs
        induction cs generalizing ms with
        | nil => simp
        | cons x cs ih => cases ms with
          | nil => simp
          | cons r ms => simp [ih]
  · intro r L h hkind
    obtain ⟨err, rfl⟩ := endKind_err hkind
    obtain ⟨L', e1, e2⟩ := herr err L
    refine ⟨_, L', e1, e2, ?_⟩
    cases err with
    | Failed y => cases y <;> exact hkind
    | _ => exact hkind
end Refine.MoulinMajorityFull.Batch
