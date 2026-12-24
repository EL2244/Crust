import NunatakCores.Entries.Witness.Batch
/-! # An honest run with all entries signs, a spoil, a win, and controls -/
noncomputable section
namespace NunatakCores.Entries.Witness
open Classical Finset Function Common Common.KeyOnly NunatakCores.Witness
variable {Q : ℕ} {g : Bytes → Out} {key : Key} {α : Type} {N : Notes row five} {B : Book row five} {X : Full row five} {U : Name → High}
  {s : Seen row} {V : Vault row}

/-- The calls after the message, on the one attempt. -/
def Late : Bytes ⊕ Ask row → Prop
  | .inl _ => True
  | .inr (.settle a ..) | .inr (.low a ..) | .inr (.resp a _) | .inr (.release a) => a = a₀
  | _ => False
/-- A record and secrets of `Statement.Signers` that give the same replies. -/
structure Tie (X : Full row five) (U : Name → High) (s : Seen row) (V : Vault row) : Prop where
  (copies : V.copies a₀ = none) (grid : (s.tries a₀).round.J = X.grids a₀)
  xi : (V.draw s a₀).items.1.xi = (X.draw a₀ 0).items.1.xi ∧ (V.draw s a₀).items.2 = (X.draw a₀ 0).items.2 ∧ (V.draw s a₀).dither = U a₀
  release : (V.draw s a₀).release = released (X.crews a₀) (X.masks a₀) (X.bits (X.plans a₀).nonce)
theorem tie_run {c : Adversary row α} (only : Only Late c) (h : Tie X U s V) {o}
    (ho : o ∈ (fixed (V := fun _ => Out) g (c.serve (deep key) (X, U))).support) :
    ∃ s', (o.1, s', V) ∈ (fixed (V := fun _ => Out) g (c.serve (keeper key) (s, V))).support ∧ Tie o.2.1 o.2.2 s' V := by
  induction c generalizing X s with
  | ret a => rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact ⟨s, (PMF.mem_support_pure_iff _ _).2 rfl, h⟩
  | draw l k ih =>
    obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    obtain ⟨s', x, z⟩ := ih b (only b hb) h ho
    exact ⟨s', (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, x⟩, z⟩
  | ask x k ih =>
    have step {r X' s'} (e1 : fixed (V := fun _ => Out) g (deep key x (X, U)) = .pure (r, X', U))
        (e2 : fixed (V := fun _ => Out) g (keeper key x (s, V)) = .pure (r, s', V)) (t : Tie X' U s' V) :
        ∃ s'', (o.1, s'', V) ∈ (fixed (V := fun _ => Out) g ((Prog.ask x k).serve (keeper key) (s, V))).support ∧ Tie o.2.1 o.2.2 s'' V := by
      erw [fixed_seq g (deep key x (X, U)), e1, PMF.pure_bind] at ho
      erw [fixed_seq g (keeper key x (s, V)), e2, PMF.pure_bind]
      exact ih r (only.2 r) t ho
    rcases x with x | x
    · exact step rfl rfl h
    cases x with
    | key | nonce | block | enter | showNonce | showBlock | spoil => exact only.1.elim
    | release a => cases (show a = a₀ from only.1); exact step rfl (by rw [← h.release]; rfl) h
    | low a b c =>
      cases (show a = a₀ from only.1)
      refine step rfl ((fixed_fmap g _ _).trans ?_) (s' := s.note (.low a₀ b c) 0) { h with }
      show PMF.map _ (truly g key (.low a₀ b c) s V) = _
      rw [truly, direct_low, opened_none h.copies]
      erw [PMF.pure_map, PMF.pure_map]
      simp only [Draw.low, Draw.point, h.grid, show (V.draw s a₀).xi' = (X.draw a₀ 0).xi' from funext fun i => by simp only [Draw.xi', h.xi.2.1]]
      rfl
    | resp a c =>
      cases (show a = a₀ from only.1)
      refine step rfl ((fixed_fmap g _ _).trans ?_) (s' := s.note (.resp a₀ c) 0)
        ⟨h.copies, h.grid, by simpa only [Vault.draw, Seen.note, Seen.mark] using h.xi, by simpa only [Vault.draw, Seen.note, Seen.mark] using h.release⟩
      show PMF.map _ (truly g key (.resp a₀ c) s V) = _
      rw [truly, direct_resp, opened_none h.copies]
      erw [PMF.pure_map, PMF.pure_map]
      simp only [Draw.resp, h.xi.1, Seen.note]
    | settle a msg ρ =>
      cases (show a = a₀ from only.1)
      have top : (X.draw a₀ (U a₀)).top ⟨⟨default, 0, 0⟩, fun b => X.named ((X.plans a₀).block b), 0⟩ ρ = (V.draw s a₀).top (s.tries a₀).setting ρ :=
        funext fun i => by simp only [Draw.top, h.xi.2.1, h.xi.2.2]; rfl
      let w := (V.draw s a₀).top (s.tries a₀).setting ρ
      refine step (r := some (w, chalOf g key.pub.pk msg w)) (X' := { X with grids := update X.grids a₀ ρ.J })
        (s' := s.note (.settle a₀ msg ρ) (w, chalOf g key.pub.pk msg w)) ?_ ((fixed_fmap g _ _).trans ?_)
        ⟨h.copies, by simp [Seen.note], by simpa only [Vault.draw, Seen.note, update_self, Full.draw] using h.xi,
          by simpa only [Vault.draw, Seen.note, update_self] using h.release⟩
      · simp only [deep, digest, challengeOf, fixed_seq, fixed_ask, fixed_ret, PMF.pure_bind, top, chalOf, muOf, w]
      · show PMF.map _ (truly g key (.settle a₀ msg ρ) s V) = _
        rw [truly, direct_settle, PMF.pure_map]

/-- The acts after the message, on the one attempt. -/
def Signing : Bytes ⊕ Call row five → Prop
  | .inr (.act 0 (.top 0 ..)) | .inr (.act 0 (.hear 0 ..)) | .inr (.act 0 (.openBlock 0 ..)) | .inr (.act 0 (.tell 0 ..))
  | .inr (.act 0 (.openNonce 0 _)) | .inr (.act 0 (.finish 0 ..)) => True
  | _ => False
/-- A network of `Statement.Signers` as one of this game. -/
def lifted (A : NunatakCores.Network row five α) : Network row five α := A.via fun
  | .inl x => call (R := Two (fun _ => Out) Move.Reply) (.inl x)
  | .inr x => if h : Stays x then mv (.old x h) else match x with
    | .act .. | .key => pure none | .propose _ | .drop .. | .restart _ => pure ()
set_option maxRecDepth 8000 in
theorem late_step {x : Call row five} (h : Signing (.inr x)) (B : Book row five) : Stays x ∧ Only Late (Book.step Q x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Adversary row β} (x : Only Late a) (y : Only Late b) : Only Late (if c then a else b) := by
    split <;> assumption
  unfold Signing at h
  split at h <;> try contradiction
  all_goals
    rename_i e; cases e
    refine ⟨trivial, ?_⟩
    simp only [Book.step]
    split; swap; trivial
    simp only [Book.act]
    split; swap; trivial
  · exact ite ⟨rfl, fun _ => trivial⟩ trivial
  · exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
  · exact ite (ite ⟨rfl, fun _ => trivial⟩ trivial) trivial
  · exact ite trivial trivial
  · exact ite (ite ⟨rfl, fun _ => trivial⟩ trivial) trivial
  · have yes {β} (o : β) : Only Late (pure o : Adversary row β) := trivial
    split_ifs
    exacts [And.intro (Eq.refl a₀) fun _ => True.intro, yes _, yes _, yes _]
theorem plays_lifted {Φ : α × Book row five → Prop} {A : NunatakCores.Network row five α} (only : Only Signing A) (h : Tie X U s V)
    (net : Net Q g key (fun o _ _ => Φ o) A B s V) : Plays Q g key (fun r => Φ (r.1, r.2.2.1)) (lifted A) (N, B, X, U) := by
  induction A generalizing B X U s with
  | ret a => exact Plays.ret (net _ ((PMF.mem_support_pure_iff _ _).2 rfl))
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (only b hb) h (fun r hr => net r ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩)) r hr
  | ask x k ih =>
    rcases x with x | x
    · exact only.1.elim
    obtain ⟨st, late⟩ := late_step (Q := Q) only.1 B
    have : lifted (.ask (.inr x) k) = mv (.old x st) >>= fun r => lifted (k r) := congrArg (Prog.bind · _) (dif_pos st)
    rw [this]
    refine Plays.step fun o ho => ?_
    rw [move, fixed_fmap] at ho
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    obtain ⟨s', x1, x2⟩ := tie_run late h hz
    refine ih _ (only.2 _) x2 fun r hr => net r ?_
    have : (Prog.ask (.inr x) k : NunatakCores.Network row five α).serve (signers Q) B =
      Book.step Q x B >>= fun o => (k o.1).serve (signers Q) o.2 := rfl
    rw [this, serve_seq, fixed_seq]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, x1, hr⟩

theorem message_only (msg : Bytes) : Only Signing (message msg) := by
  have step {β} {x : Act row five} {k : Option x.Shows → NunatakCores.Network row five β} (h : Signing (.inr (.act 0 x)))
      (h' : ∀ r, Only Signing (k r)) : Only Signing (NunatakCores.Witness.act x >>= k) := ⟨h, h'⟩
  simp only [message, stage, bind_assoc, pure_bind]
  iterate 20 refine step True.intro fun _ => ?_
  exact True.intro
/-- The rounding on the cells of all three signers, both passes, and steps 1 to 4. -/
def rest (z : Third) (J₀ J₁ : Vec 6 ℕ) (msg : Bytes) : Network row five (High × Vec 5 Fq × Option (Vec 5 ℤ)) := do
  let _ ← new (.round 0 ⟨(honestRound ⟨0, 0, 0, 0⟩ ![J₁, z.cells] J₀).J, 0, ()⟩ false)
  let _ ← old (.pass 0); let _ ← old (.pass 1)
  lifted (message msg)
/-- **An honest run with all entries signs.** After both entries, in either order (`entries_end`), let no term be void. If the attempt passes
Test, each run of the rest shows the sum over both honest signers and signs the message, and the triple formed from `w₁`, `ψ`, `g`, this sum and
the third signer's term is valid unless it has over 55 hints. -/
theorem rest_signs (hs : Short key.2) (msg : Bytes) {z : Third} (hz : Short z.m ∧ row.cells z.d = some z.cells) {γ d₀ d₁ v J₀ J₁}
    (h : Summed key z γ d₀ d₁ v (N, B, X, U)) (h0 : row.cells d₀ = some J₀) (h1 : row.cells d₁ = some J₁) :
    let o : Others 2 := ⟨![X.masks a₀ 1, z.m], ![X.bits a₀ 1, z.u], ![v, 0], ![d₁, z.d]⟩
    let σ : Setting row := ⟨⟨(), X.bits a₀ 1 + z.u, γ⟩, fun _ => (), o.R key.1.2 γ⟩
    let ρ := honestRound o ![J₁, z.cells] J₀; let pk := key.pub.pk
    row.Test ((own X U).view key.2 σ ρ (chalOf g pk msg ((own X U).top σ ρ))) →
    Plays Q g key (fun r => r.2.2.1.signed = [msg] ∧ ∃ sum, r.1.2.2 = some sum ∧
      let sig := formed pk (take 48 (g (muOf g pk msg ++ w1Encode r.1.1))) (chalOf g pk msg r.1.1) r.1.1 r.1.2.1 γ
        (sum + fun i => 8 * z.m.1 i + (z.u i).val)
      weight sig.h ≤ 55 → accepted g pk (msg, sig) = 1) (rest z J₀ J₁ msg) (N, B, X, U) := by
  intro o σ ρ pk t
  have honest : o.Honest key.1.2 σ ρ (own X U) := by
    have := honest_of (key := key) (o := o) (cells := ![J₁, z.cells]) (γ := γ) (own := J₀) (rest := X.bits a₀ 1 + z.u)
      (s := { tries := fun _ => { plan := items, setting := σ } })
      (V := { nonces := fun _ => (own X U).items.1, cores := X.cores, masks := fun _ => X.masks a₀ 0, dithers := U })
      (Fin.forall_fin_two.2 ⟨h.masks.2, hz.1⟩) (Fin.forall_fin_two.2 ⟨h1, hz.2⟩) (by simp [o]) ⟨rfl, h.arc, h.sum ▸ h0, h.masks.1⟩
    exact this
  have done := honestSigns row 2 o g key.1 key.2 σ ρ (own X U) msg row_ok ⟨le_rfl, .inl ⟨rfl, by norm_num⟩⟩ hs honest t
  have turn : N.turned a₀ ⟨(honestRound ⟨0, 0, 0, 0⟩ ![J₁, z.cells] J₀).J, 0, ()⟩ = ρ := by
    simp only [Notes.turned, show N.seen a₀ = _ from h.seen, ρ, honestRound, o, Round.mk.injEq, true_and, and_true]
    funext i; simp
  refine Plays.new h.key h.req ⟨h.rounds, honestRound_grid o ![J₁, z.cells] J₀, h.ins, fun e => by simpa [h0, h1] using h.voids e, h.spoiled⟩ fun r hr => ?_
  rw [(PMF.mem_support_pure_iff _ _).1 hr, turn]
  generalize hB : Book.mk (p := row) (Γ := five) .. = B'
  obtain ⟨run, st, rd⟩ : Running key B' {y | items.Names y} ∧ B'.status 0 0 = .joined ∧ B'.rounds a₀ = some (ρ, false) := by
    subst hB; exact ⟨{ h.toRunning with }, h.joined, by simp only [update_self]⟩
  -- One draw with the view of signer 0 and the sum as its release.
  let u : Vec 5 ℤ := fun i => (X.bits a₀ 0 i).val + (X.bits a₀ 1 i).val
  let x : Draw row := ⟨({ X.nonces a₀ with u := fun i => (u i : ℤ) }, (own X U).items.2),
    (fun i => (X.masks a₀ 0).1 i + (X.masks a₀ 1).1 i + u i / 8, 0), U a₀⟩
  let s : Seen row := { tries := fun _ => { plan := items, setting := σ, round := ⟨X.grids a₀, 0, ()⟩ } }
  let V : Vault row := { nonces := fun _ => x.items.1, cores := X.cores, masks := fun _ => x.masks, dithers := U }
  have rel : x.release = (own X U).release + fun i => 8 * (X.masks a₀ 1).1 i + (X.bits a₀ 1 i).val := funext fun i => by
    simp only [Draw.release, x, own, Pi.add_apply, ZMod.val_intCast, u]; omega
  have tie : Tie X U s V := ⟨rfl, rfl, by simp only [Full.draw, show X.plans a₀ = _ from h.plans.1]; exact ⟨rfl, rfl, rfl⟩, by
    rw [show V.draw s a₀ = x from rfl, rel, show X.crews a₀ = _ from h.plans.2.1, show X.plans a₀ = _ from h.plans.1]
    funext i; simp only [released, sum_pair (Ne.symm one_ne), Pi.add_apply, Draw.release, own, items]⟩
  have made (y) (hy : one.New 0 y) : y ∈ B'.made := run.made ▸ one_new.1 hy
  have rounds (i) (hi : i < one.size) : B'.rounds (0, i) ≠ none := by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; simp [rd]
  have st1 : (B'.pass 0 one 0).status 1 0 = .joined := (B'.setStatus_status 0 0 .passed 1 0).trans ((if_neg (by decide)).trans run.status)
  have st0 : (B'.pass 0 one 0).status 0 0 = .passed := (B'.setStatus_status 0 0 .passed 0 0).trans (if_pos ⟨rfl, rfl⟩)
  refine Plays.quiet run.key run.req (if_pos ⟨st, run.on, run.spoiled, made, rounds⟩) ?_
  refine Plays.quiet run.key run.req (if_pos ⟨st1, all_honest.2 ⟨by simp [st0], by simp [st1]⟩, run.spoiled, made, rounds⟩) ?_
  have other (B : Book row five) : (B.pass 0 one 1).phase 0 = B.phase 0 ∧ (B.pass 0 one 1).kept 0 = B.kept 0 := by
    simp only [Book.pass, update_of_ne (Ne.symm one_ne), and_self]
  have ready : Ready key ρ ((B'.pass 0 one 0).pass 0 one 1) s V := ⟨⟨run.key, run.req, run.sent, run.signed⟩,
    all_honest.2 ⟨(other _).1 ▸ (pass_ready 0 rd).1, (pass_ready (B := B'.pass 0 one 0) 1 rd).1⟩,
    all_honest.2 ⟨fun y hy => (other _).2 ▸ (pass_ready 0 rd).2 y hy, (pass_ready (B := B'.pass 0 one 0) 1 rd).2⟩,
    rd, run.tops, run.opens, rfl, rfl⟩
  have net := message_ends (Q := Q) (g := g) (msg := msg) (σ := σ) (x := x) (w := (own X U).top σ ρ) ready rfl rfl rfl t
  intro r hr
  obtain ⟨a, b⟩ := plays_lifted (N := N) (message_only msg) tie net r hr
  refine ⟨b, x.release, by rw [show r.1 = _ from a], ?_⟩
  rw [show r.1 = _ from a, rel]
  have e : ((own X U).release + fun i => 8 * (X.masks a₀ 1).1 i + (X.bits a₀ 1 i).val) + (fun i => 8 * z.m.1 i + (z.u i).val) =
      (own X U).release + fun i => 8 * o.m i + o.U i := funext fun i => by simp [o, Others.m, Others.U]; ring
  rw [e]
  intro sig hw
  exact (congrArg (· True) (done hw)).trans (PMF.pure_apply_self _)

/-- **A spoil path.** After a spoil the items and the dither show, and then both signers enter. -/
theorem spoil_path (h : Early key B {y | items.Names y}) (np : ∀ j, B.status j 0 ≠ .passed) (hQ : 1 ≤ Q) (R γ) :
    Plays Q g key (fun r => r.1 ≠ none ∧ r.2.1.ins a₀ = {1, 0}) (do
      let _ ← new (.start 0); let _ ← old .spoil; let _ ← new (.showNonce a₀); let _ ← new (.showBlock (a₀, 0))
      let _ ← new (.showBlock (a₀, 1)); let _ ← new (.showBlock (a₀, 2)); let _ ← new (.showDither 0)
      let _ ← new (.enter 0 0 R γ); let o ← new (.enter 0 1 R γ); pure o) ({}, B, X, U) := by
  have has {y} (e : items.Names y) : (one.New 0 y ∨ one.Carries y) ∧ y ∈ B.made := ⟨.inl (one_new.2 e), h.made ▸ e⟩
  have hon : five.honest one.crew = {0, 1} := by decide
  refine Plays.new h.key h.req ⟨h.on, Nat.one_pos, rfl⟩ fun o ho => ?_
  simp only [answers, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  obtain ⟨u', -, v, -, rfl⟩ := ho
  refine Plays.quiet h.key h.req (if_pos ⟨h.on, np⟩) ?_
  refine Plays.new h.key h.req ⟨.inl rfl, has (.inl rfl)⟩ fun o ho => ?_
  rw [(PMF.mem_support_pure_iff _ _).1 ho]
  iterate 3
    refine Plays.new h.key h.req ⟨.inl rfl, has (.inr ⟨_, rfl⟩)⟩ fun o ho => ?_
    rw [(PMF.mem_support_pure_iff _ _).1 ho]
  refine Plays.new h.key h.req ⟨.inl rfl, by simp [Notes.note]⟩ fun o ho => ?_
  rw [(PMF.mem_support_pure_iff _ _).1 ho]
  have all (y) (hy : one.Names 0 0 y) : y ∈ insert (Item.block (a₀, 2)) (insert (.block (a₀, 1)) (insert (.block (a₀, 0))
      (insert (.nonce a₀) (∅ : Set (Item row))))) := by
    rcases (one_names.1 hy).2 with rfl | ⟨b, rfl⟩
    · simp [items]
    · fin_cases b <;> simp [items, Plan.block]
  iterate 2
    refine Plays.new h.key h.req ⟨by simp [Notes.note], by simp [Notes.note, hon], by simpa [Notes.note] using hQ,
      fun y hy => (has (one_names.1 hy).2).2, fun _ => ⟨.inl rfl, all⟩⟩ fun o ho => ?_
    simp only [answers, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
    obtain ⟨m, -, d, -, rfl⟩ := ho
  exact Plays.ret ⟨nofun, by simp [Notes.note]⟩
/-- **The game is won for sure** by an adversary with no bound on its work. -/
theorem winnable (p : Profile) (Γ : Parties) (e : Extra Γ) (Q : ℕ) : Pr (signing (p := p) e Q
    (call (R := Two (fun _ => Out) Move.Reply) (.inr (.old .key trivial)) >>= forge fun x => call (R := Two (fun _ => Out) Move.Reply) (.inl x))) = 1 :=
  sure fun g => by
    rw [signing, fixed_seq, fixed_draw, ← mean_ind_true, mean_bind]
    refine (mean_congr _ fun key hk => ?_).trans (mean_const _ 1)
    rw [mean_ind_true, ← forged_valid g hk]
    simp only [forge, digest, challengeOf, bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, move, Book.step, vault, serve_map, deep,
      map_pure, Option.getD_some, bind_map_left, fixed_seq, fixed_ask, PMF.pure_bind, accepted, muOf, List.not_mem_nil, not_false_eq_true,
      and_true, bind_pure]
/-- Control: if all signers of a set lie in `C⁺`, the rounding shows the lift of the nonce modulo 8, and each entry shows its whole term. -/
theorem all_inside {p : Profile} {Γ : Parties} (e : Extra Γ) (A n) (r : Request p Γ) (N s) (h : Γ.signers r.crew ⊆ e.plus r.crew) :
    (∀ i v named, ∀ o ∈ (answers e A n r N (.nonce i v named) s).support, let x := o.2.2.1.nonces (n, i)
      o.1 = fun l => (∑ j ∈ Γ.signers r.crew, named j) l - p.lift v x.xi x.coins l) ∧
    ∀ i j R γ, j ∈ Γ.signers r.crew → ∀ o ∈ (answers e A n r N (.enter i j R γ) s).support, o.1.2 ≠ none := by
  obtain ⟨B, X, U⟩ := s
  refine ⟨fun i v named o ho => ?_, fun i j R γ hj o ho => ?_⟩ <;>
    simp only [answers, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  · obtain ⟨ξ, -, ω, -, u, hu, rfl⟩ := ho
    have : ∑ j ∈ Γ.signers r.crew, u j = ∑ j ∈ Γ.signers r.crew, named j := sum_congr rfl fun j hj => by
      have := Local.mem_each hu j
      rw [if_pos (h hj)] at this
      exact (PMF.mem_support_pure_iff _ _).1 this
    funext l; simp only [Nonce.arc, update_self, this, Pi.zero_apply, add_zero]
  · obtain ⟨m, -, d, -, rfl⟩ := ho
    simp [Extra.cells, h hj]
end NunatakCores.Entries.Witness
