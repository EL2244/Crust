import Refine.MoulinMajorityFull.Proof.KeyRunOnStep
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable {G : Setup} {Self S β γ T L : Type}

theorem meets_bind_gen {T₁ T L₁ L γ β : Type} {X : Tables} {line₁ : L₁ → Line} {line : L → Line}
    {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop} {R₁ : T₁ → L₁ → γ → Prop} {R : T → L → β → Prop}
    {c₁ : Aeneas.Std.Result (T₁ × L₁)} {k : T₁ × L₁ → Aeneas.Std.Result (T × L)} {p : Prg γ} {f : γ → Prg β} {l : Line}
    (h₁ : Meets X line₁ kind₁ c₁ p l R₁)
    (hok : ∀ t L₁ a, R₁ t L₁ a → Meets X line kind (k (t, L₁)) (f a) (line₁ L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t' L', k (t, L₁) = .ok (t', L') ∧ line L' = line₁ L₁ ∧ kind t' h) :
    Meets X line kind (c₁ >>= k) (p >>= f) l R := by
  unfold Meets at h₁ ⊢
  intro hg
  have ha := pointsAsked_prg_bind X p f l
  have h₁ := h₁ fun z hz => hg z (by rw [ha]; exact List.mem_append_left _ hz)
  rw [exec_prg_bind]
  rcases he : exec X p.run l with ⟨(h | a) | _ | _, l'⟩ <;> rw [he] at h₁ ha
  · obtain ⟨t, L₁, hc, hl, hk⟩ := h₁
    obtain ⟨t', L', hk', hl', hkind⟩ := herr t L₁ h hk
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk'], hl'.trans hl, hkind⟩
  · obtain ⟨t, L₁, hc, hl, hR⟩ := h₁
    have hm := hok t L₁ a hR
    unfold Meets at hm
    rw [hl] at hm
    rw [hc, Aeneas.Std.bind_tc_ok]
    exact hm fun z hz => hg z (by rw [ha]; exact List.mem_append_right _ hz)
  · intro ho
    obtain ⟨t, L₁, hc, hl, h, hk⟩ := h₁ ho
    obtain ⟨t', L', hk', hl', hkind⟩ := herr t L₁ h hk
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hk'], hl'.trans hl, h, hkind⟩
  · trivial

theorem meets_send_head_gen {L₁ : Type} {line₁ : L₁ → Line} {line : L → Line} {p : Role G S} {X : Tables}
    {c : Result (core.result.Result T End × L₁)}
    {s : Outgoing G (PartyState G)} {κ : Broadcast G → (Party G → Vals) → PreCommit G β} {σ : S} {l : Line}
    {Q : T → L₁ → Landing G → S → Prop} {R : core.result.Result γ End → L → Last β × S → Prop}
    {F : core.result.Result T End × L₁ → Result (core.result.Result γ End × L)}
    (h : Meets X line₁ endKind c ((p.head (s.body (p.own σ)) s.echo s.lists s.spread s.step).run σ) l
      fun r L' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ Q d L' y v.2)
    (hok : ∀ d L' y σ', Q d L' y σ' → ∃ σ₁ σ₂, (p.tail y).run σ' = pure ((y.r, y.lst), σ₁) ∧
      (p.after s.echo s.lists s.spread).run σ₁ = pure ((), σ₂) ∧
      Meets X line endKind (F (.Ok d, L')) ((earlyP p (κ y.r y.lst)).run σ₂) (line₁ L') R)
    (herr : ∀ e L', ∃ L'', F (.Err e, L') = ok (.Err e, L'') ∧ line L'' = line₁ L') :
    Meets X line endKind (c >>= F) ((earlyP p (.send s κ)).run σ) l R := by
  simp only [earlyP, Role.oneRound, StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc]
  refine meets_bind_gen (k := F) h ?_ ?_
  · rintro _ L' ⟨_, σ'⟩ ⟨d, y, rfl, rfl, hQ⟩
    obtain ⟨σ₁, σ₂, e1, e2, hm⟩ := hok d L' y σ' hQ
    simp only [StateT.run_map, e1, map_pure, pure_bind, StateT.run_bind, e2]
    exact hm
  · intro r L' h he
    obtain ⟨e, rfl⟩ := endKind_err he
    obtain ⟨L'', e1, e2⟩ := herr e L'
    refine ⟨_, L'', e1, e2, ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he

variable [X : MoulinMajority.Rust.Ext]

theorem show_step_gen {I : prep.Running Self} {line : Self → Line} {p : Role G S} {Rel : Self → S → Prop}
    {ridOf : S → Bytes} {taskOf : S → MoulinMajority.Task G} {member : Bool}
    {Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop}
    {Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop} {Shown : program.Program → S → Bytes → Prop}
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown)
    {nOf : S → ℕ} {t : MoulinMajority.Task G} {i : Party G} (hP : ShowParty p Rel nOf t i Flight Out Shown)
    {o : PartyState G} {R : β → γ → Prop} {a : Affine → Fp} {plain kept : Array Fp} {pts : Bool → ℕ → Fp}
    (hp : pts false = rd' plain) (hk : pts true = rd' kept)
    {x : Self} {s : S} (hx : Rel x s) (ho : p.own s = o) {n : ℕ} (hn : nOf s = n)
    {m m' : Prog} {c' : program.Program} (hc' : Prog.Is c' m') {Q Q' : Ys → Program Fp γ}
    {e : PreCommit G (β × List OpenedRelation × ℕ)} (hA : ShowsAt t i o R a plain kept Q e m n)
    (hs : ∀ ys, Prog.Steps pts ys m m' [Q ys] [Q' ys]) (hq : ∀ ys, (Q ys).Flies)
    (hform : t.rounds.getD (n - 1) [] = [.sum t.dealers [(false, m'.waiting)]]) (hfol : i ∈ t.dealers → m'.follows = false)
    (hn32 : n < 32)
    (hg : m'.landed = m.landed ∧ m'.values = m.values)
    (hquiet : ∀ y σ, y.n + 2 = nOf σ → nOf σ = n + 1 → p.own σ = o → ∃ σ₁, (p.tail y).run σ = pure ((y.r, y.lst), σ₁) ∧
      (∀ z, Rel z σ → Rel z σ₁) ∧ nOf σ₁ = nOf σ ∧ ∀ z, Rel z σ → p.own σ₁ = p.own σ)
    {δ Lz : Type} {line' : Lz → Line} {Rf : core.result.Result δ End → Lz → Last (β × List OpenedRelation × ℕ) × S → Prop}
    {F : core.result.Result Unit End × (Self × program.Program) → Result (core.result.Result δ End × Lz)}
    (hok : ∀ x' c'' s' e' (sums : List Fp), Rel x' s' → nOf s' = n + 1 → p.own s' = o →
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
  have hm := show_meets hI hx hc' (hP.ready x s c' m' hx hc' hfol (by rw [hg.1, hg.2, hland, hlen]) (by rw [hn]; exact hn32) ⟨[], by rw [hn]; exact hform⟩) (b := body (p.own s)) (echo := ∅) (lists := false) (spread := false) (step := .other)
    (fun en fs' dt' hsh hbf hdt => by
      refine hP.round s m'.waiting en fs' dt' _ ⟨x, hx⟩ (by rw [hn]; exact hform) hbf hdt ?_ (hbody _)
      rw [hP.shown s c' m' _ hsh hc' hfol (by rw [hg.1, hg.2, hland, hlen]) (by rw [hn]; exact hn32)
        ⟨[], by rw [hn]; exact hform⟩, ho, hn, hsum, paddedC_vals, hwait, hpath]
      split_ifs
      · congr 2
        funext j
        rw [rd_toArray]
      · rfl)
    (fun fs' ld x' s' y hbf hR hout => hP.sums _ fs' ld s' y hbf ⟨x', hR⟩ hout)
  have hm' := meets_and_exec hm (fun b => match b.1 with | .done y => nOf b.2 = n + 1 ∧ p.own b.2 = o ∧ y.n + 2 = nOf b.2 | .last _ => True)
    (fun b l' hb => by
      rcases b with ⟨y | _, s'⟩
      · obtain ⟨h1, h2, h3⟩ := hP.head _ s _ l' y s' hb
        exact ⟨h1.trans (by rw [hn]), h2.trans ho, h3⟩
      · trivial)
  refine meets_send_head_gen (line₁ := fun z : Self × program.Program => line z.1)
    (s := { body := body, echo := ∅, lists := false, spread := false, step := .other })
    (Q := fun _ L' y σ' => Rel L'.1 σ' ∧ Prog.Is L'.2 (m'.land (landedSums m'.waiting y.r)) ∧ Ext c' L'.2 ∧
      nOf σ' = n + 1 ∧ p.own σ' = o ∧ y.n + 2 = nOf σ') ?_ ?_ herr
  · refine meets_weaken hm' (fun _ _ h => h) ?_
    rintro _ L' ⟨b1, σ'⟩ ⟨⟨hR, fs', ld, y, hbf, rfl, hv, hout, his, hext⟩, hPb⟩
    simp only at hv hPb hR
    subst hv
    exact ⟨(), y, rfl, rfl, hR, his, hext, hPb⟩
  · rintro ⟨⟩ ⟨z1, z2⟩ y σ' ⟨hR, his, hext, hn', ho', hyn⟩
    obtain ⟨σ₁, e1, hR1, hn1, ho1⟩ := hquiet y σ' hyn hn' ho'
    replace ho1 := ho1 _ hR
    refine ⟨σ₁, σ₁, e1, hP.after σ₁, ?_⟩
    refine hok z1 z2 σ₁ (κ y.r y.lst) _ (hR1 _ hR) (hn1.trans hn') (ho1.trans ho') (by simp [landedSums]) his hext ?_
    have hb0 := (Prog.steps_one.1 (hs (m.path 0))).2.1
    have hcount : m.count ≤ m'.count := by
      have := congrArg List.length hb0.1
      simp only [Prog.board, List.length_map, List.length_append] at this
      simp only [Prog.count]; omega
    have hsl : (landedSums m'.waiting y.r).length = m'.waiting := by simp [landedSums]
    refine ⟨hrest _ _, ?_, ?_, fun v' => ?_⟩
    · show (m'.values ++ landedSums m'.waiting y.r).length = m'.claims.length
      rw [List.length_append, hsl]
      simp only [Prog.waiting, Prog.count, hg.2, hlen] at hcount ⊢
      omega
    · simp [Prog.land, Prog.count]
    · set sums := landedSums m'.waiting y.r with hsums
      set w : ℕ → Fp := fun i => if i < sums.length then sums.getD i 0 else v' (i - sums.length) with hw
      have hp' : (m'.land sums).path v' = m.path w := by rw [Prog.Round.land_path, hpath]
      obtain ⟨seen', hAg, hseen⟩ := hagree w
      obtain ⟨sent', κ', he', -, hk''⟩ := shows_send t i o hp hk hAg (hs _) (hq _) hl' (hc0 _)
      injection he' with _ hκ
      subst hκ
      have hr : ∀ j < (m'.boarding (m.path w)).length, (y.r.sum j).1 = m.path w (m.count + j) := by
        intro j hj
        rw [hwait] at hj
        have hj' : j < sums.length := by rw [hsl]; exact hj
        simp only [Prog.path, hlen, show ¬ (m.count + j < m.count) by omega, if_false, Nat.add_sub_cancel_left, hw,
          hsums, landedSums]
        simp [List.getD_eq_getElem?_getD, hj]
      refine ⟨_, by rw [hp']; exact hk'' y.r y.lst hr, ?_⟩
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

end Refine.MoulinMajorityFull
