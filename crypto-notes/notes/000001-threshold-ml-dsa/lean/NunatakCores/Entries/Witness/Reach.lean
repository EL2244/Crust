import NunatakCores.Entries.Witness.Play
import NunatakCores.Witness.Reach
/-! # A run with all entries that ends in an accepted signature -/
noncomputable section
namespace NunatakCores.Entries.Witness
open Classical Finset Function Common Common.KeyOnly NunatakCores.Witness
variable {Q : ℕ} {g : Bytes → Out} {key : Key} {α β : Type} {N : Notes row five} {B : Book row five} {X : Full row five} {U : Name → High}
  {Φ : α × State row five → Prop}
/-- The value that shows is the sum over both honest signers. -/
theorem rest_shows (hs : Short key.2) (msg : Bytes) {z : Third} (hz : Short z.m ∧ row.cells z.d = some z.cells) {γ d₀ d₁ v J₀ J₁}
    (h : Summed key z γ d₀ d₁ v (N, B, X, U)) (h0 : row.cells d₀ = some J₀) (h1 : row.cells d₁ = some J₁) :
    let o : Others 2 := ⟨![X.masks a₀ 1, z.m], ![X.bits a₀ 1, z.u], ![v, 0], ![d₁, z.d]⟩
    let σ : Setting row := ⟨⟨(), X.bits a₀ 1 + z.u, γ⟩, fun _ => (), o.R key.1.2 γ⟩
    let ρ := honestRound o ![J₁, z.cells] J₀; let pk := key.pub.pk
    row.Test ((own X U).view key.2 σ ρ (chalOf g pk msg ((own X U).top σ ρ))) →
    Plays Q g key (fun r => r.2.2.1.signed = [msg] ∧ r.1 = ((own X U).top σ ρ, (own X U).resp key.2 (chalOf g pk msg ((own X U).top σ ρ)),
      some ((own X U).release + fun i => 8 * (X.masks a₀ 1).1 i + (X.bits a₀ 1 i).val))) (rest z J₀ J₁ msg) (N, B, X, U) := by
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
  exact ⟨b, by rw [show r.1 = _ from a, rel]; rfl⟩

variable (Q g key) in
/-- Some run of the network meets `Φ`. -/
def May (Φ : α × State row five → Prop) (A : Network row five α) (t : State row five) : Prop :=
  ∃ r ∈ (fixed (V := fun _ => Out) g (A.serve (front Q key extra) t)).support, Φ r
theorem May.seq {Ψ : β × State row five → Prop} {A : Network row five α} {k : α → Network row five β} {t}
    (h : May Q g key (fun o => May Q g key Ψ (k o.1) o.2) A t) : May Q g key Ψ (A >>= k) t := by
  obtain ⟨b, hb, r, hr, e⟩ := h
  exact ⟨r, by rw [serve_seq, fixed_seq]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩, e⟩
theorem May.step {x : Move row five} {k : x.Reply → Network row five α} {t} (o)
    (ho : o ∈ (fixed (V := fun _ => Out) g (move extra Q key x t)).support) (h : May Q g key Φ (k o.1) o.2) : May Q g key Φ (mv x >>= k) t :=
  May.seq ⟨o, by rw [mv, serve_call]; exact ho, h⟩
theorem May.new {x : Step row five} {k : Option x.Shows → Network row five α} (hk : B.key = some key.pub) (hr : B.requests[0]? = some one)
    (ad : N.Admits Q B 0 one x) (o) (ho : o ∈ (answers extra key.1.2 0 one N x (B, X, U)).support)
    (h : May Q g key Φ (k (some o.1)) (N.note 0 x o.1, o.2)) : May Q g key Φ (new x >>= k) (N, B, X, U) :=
  May.step (some o.1, N.note 0 x o.1, o.2) (by
    simp only [move, hk, hr, if_pos ad, fixed_fmap, fixed_draw]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩) h
theorem May.old {x : Act row five} {st} {k : Option x.Shows → Network row five α} (hk : B.key = some key.pub) (hr : B.requests[0]? = some one)
    {c} (e : B.act Q key.pub.pk 0 one x = c) (o) (ho : o ∈ (fixed (V := fun _ => Out) g (c.serve (deep key) (X, U))).support)
    (h : May Q g key Φ (k o.1.1) (N, o.1.2, o.2)) : May Q g key Φ (old x st >>= k) (N, B, X, U) :=
  May.step (o.1.1, N, o.1.2, o.2) (by
    simp only [move, Book.step, hk, hr, e, fixed_fmap]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩) h
theorem may_block (b : row.Slot) (c : Core row) {M} {k : Option Unit → Network row five α} (h : Early key B M) (new : Item.block (a₀, b) ∉ M)
    (go : ∀ B', Early key B' (insert (.block (a₀, b)) M) →
      May Q g key Φ (k (some ())) (N, B', { X with cores := update X.cores (a₀, b) c, named := update X.named (a₀, b) () }, U)) :
    May Q g key Φ (old (.block 0 b ()) >>= k) (N, B, X, U) := by
  refine May.old h.key h.req (if_pos ⟨h.on, one_new.2 (.inr ⟨b, rfl⟩), h.made ▸ new⟩)
    ((some (), { B with made := insert (.block (a₀, b)) B.made }), { X with cores := update X.cores (a₀, b) c, named := update X.named (a₀, b) () }, U) ?_
    (go _ { h with made := congrArg (insert (Item.block (a₀, b))) h.made })
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨c, ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  simp only [newCore, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨c.xi, PMF.mem_support_uniformOfFintype _, c.coins, PMF.mem_support_uniformOfFintype _, rfl⟩
def nil : Third := ⟨0, 0, 0, 0⟩
theorem key_zero : (0 : Pair) ∈ Stock.key.support := by
  simp only [Stock.key, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, zero_box 4 (by decide), 0, zero_box 4 (by decide), rfl⟩
theorem cells_zero : row.cells 0 = some 0 := Local.cells_some.2 fun i => ⟨show (0 : Fq) ≠ -1 by decide, by simp⟩
/-- Each draw with masks in range is that of some run of the entries, with the hidden signer last. -/
theorem entries_reach (hQ : 1 ≤ Q) (x : Draw row) (hm : x.masks ∈ Stock.key.support) (arc : x.items.1.arc () 0 = 0) (d₁ : Vec 6 Fq) :
    May Q g key (fun r => own r.2.2.2.1 r.2.2.2.2 = x ∧
      (∃ γ d, r.1 = (γ, row.cells d₁, row.cells d) ∧ γ = 0 ∧ d + d₁ = x.term key.1.2 (key.1.2.app ((8⁻¹ : Fq) • up (0 : Vec 5 (ZMod 8)) - fun _ => (G : Fq)))) ∧
      r.2.1.seen a₀ = some 0 ∧ r.2.2.2.1.masks a₀ 1 = 0 ∧ r.2.2.2.1.bits a₀ 1 = 0) (entries nil 1 0) ({}, {}, {}, 0) := by
  refine May.step _ ((PMF.mem_support_pure_iff _ _).2 rfl) ?_
  refine May.step _ ((PMF.mem_support_pure_iff _ _).2 rfl) ?_
  refine May.old rfl rfl (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩) _ ((PMF.mem_support_pure_iff _ _).2 rfl) ?_
  refine May.old rfl rfl (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩) _ ((PMF.mem_support_pure_iff _ _).2 rfl) ?_
  dsimp only
  generalize hB : Book.setStatus (p := row) (Γ := five) _ 1 0 _ = B
  have h : Early key B ∅ := hB ▸ ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, nofun, id, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  let u : Bits five := fun j => if j = 0 then x.items.1.u else 0
  have s3 : ∑ l ∈ five.signers one.crew, u l = x.items.1.u := by
    rw [show five.signers one.crew = {0, 1, 2} from rfl, sum_insert (by decide), sum_pair (by decide)]; simp [u]
  have hu : u ∈ (bits extra one.crew fun _ => nil.u).support := by
    rw [bits, ← Common.Subgaussian.pi_eq_each, PMF.mem_support_iff, Common.Subgaussian.pi_apply]
    refine prod_ne_zero_iff.2 fun j _ => (PMF.mem_support_iff _ _).1 ?_
    split_ifs with c
    · have : j ≠ 0 := by rintro rfl; exact absurd c (by decide)
      exact (PMF.mem_support_pure_iff _ _).2 (by simp [u, this, nil])
    · exact PMF.mem_support_uniformOfFintype _
  refine May.new h.key h.req ⟨h.on, one_new.2 (.inl rfl), h.made ▸ id⟩ _ (by
    simp only [answers, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨x.items.1.xi, PMF.mem_support_uniformOfFintype _, x.items.1.coins, PMF.mem_support_uniformOfFintype _, u, hu, rfl⟩) ?_
  refine may_block 0 (x.items.2 0) (M := {.nonce a₀}) { h with made := by simp [h.made] } (by simp) fun B h =>
    may_block 1 (x.items.2 1) h (by simp) fun B h => may_block 2 (x.items.2 2) h (by simp) fun B h => ?_
  have made (y) (hy : one.Names 0 0 y) : y ∈ B.made := by
    rw [h.made]
    rcases (one_names.1 hy).2 with rfl | ⟨b, rfl⟩
    · simp [items]
    · fin_cases b <;> simp [items, Plan.block]
  have hon : five.honest one.crew = {0, 1} := by decide
  refine May.new h.key h.req ⟨h.on, Nat.one_pos, rfl⟩ _ (by
    simp only [answers, extra, bind, pure, PMF.monad_map_eq_map, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_map_iff]
    exact ⟨x.dither, PMF.mem_support_uniformOfFintype _, _, ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩, rfl⟩) ?_
  refine May.new h.key h.req ⟨by simp [Notes.note], by simp [Notes.note, hon], by simpa [Notes.note] using hQ, made, fun s => absurd s h.spoiled⟩ _ (by
    simp only [answers, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, key_zero, d₁, by rw [if_neg (by simp only [Notes.Last, Notes.note, hon]; decide)]; exact PMF.mem_support_uniformOfFintype _, rfl⟩) ?_
  have cores : (fun b => update (update (update (fun _ => (⟨0, default⟩ : Core row)) (a₀, (0 : row.Slot)) (x.items.2 0)) (a₀, 1) (x.items.2 1)) (a₀, 2) (x.items.2 2) (a₀, b)) = x.items.2 :=
    funext fun b => by fin_cases b <;> simp
  have γ : Nonce.arc (p := row) ⟨x.items.1.xi, x.items.1.coins, ∑ l ∈ ({0, 1, 2} : Finset (Fin 5)), u l⟩ () 0 = 0 := by
    rw [show ∑ l ∈ ({0, 1, 2} : Finset (Fin 5)), u l = _ from s3]; exact arc
  obtain ⟨d, hd0⟩ : ∃ d, d + d₁ = x.term key.1.2 (key.1.2.app ((8⁻¹ : Fq) • up (0 : Vec 5 (ZMod 8)) - fun _ => (G : Fq))) := ⟨_, sub_add_cancel _ _⟩
  refine May.new h.key h.req ⟨by simp [Notes.note], by simp [Notes.note, hon], by simpa [Notes.note] using hQ, made, fun s => absurd s h.spoiled⟩ _ (by
    simp only [answers, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨x.masks, hm, d, by rw [if_pos (by simp [Notes.Last, Notes.note, hon, pair_comm])]; exact (PMF.mem_support_pure_iff _ _).2 (by
      rw [eq_sub_of_add_eq hd0, term_split]
      have z : modq (fun i => (((0 : High) i).val : ℤ)) = (0 : Vec 6 Fq) := funext fun i => by simp [modq]
      have e0 : entry key.1.2 0 0 = 0 := by simp [entry, up_zero, modq_zero, app_zero]
      simp only [Notes.note, Notes.sixteenth, update_self, Option.getD_some, z, smul_zero, γ]
      simp only [first_terms, one_plan, Pi.zero_apply, items, u, nil, if_true, update_self,
        if_neg one_ne, e0, hiddenSum, Full.draw, Plan.block, sub_zero, add_zero, zero_add, Key.pub, cores]
      unfold Draw.xi'
      dsimp only
      abel), rfl⟩) ?_
  refine ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [own, update_self, cores, u, if_true]
  · exact ⟨_, d, by simp only [Option.bind_some, Extra.cells]; rfl, γ, hd0⟩
  · simp [Notes.note]; rfl
  · simp [update_of_ne one_ne]
  · simp [u]

open Local in
/-- Some run of the whole play with all entries signs the message and gives a triple that the stock verifier accepts. -/
theorem plays_all (hQ : 1 ≤ Q) (hs : Short key.2) (msg : Bytes) :
    May Q g key (fun r => r.2.2.1.signed = [msg] ∧ ∃ sum, r.1.2.2.2 = some sum ∧ accepted g key.pub.pk
      (msg, formed key.pub.pk (take 48 (g (muOf g key.pub.pk msg ++ w1Encode r.1.2.1))) (chalOf g key.pub.pk msg r.1.2.1) r.1.2.1 r.1.2.2.1 r.1.1 sum) = 1)
      (do let e ← entries nil 1 0; pure (e.1, ← rest nil (e.2.2.getD 0) (e.2.1.getD 0) msg)) ({}, {}, {}, 0) := by
  obtain ⟨x, hx, t, valid⟩ := signs_somewhere g key.1 key.2 hs msg 0
  obtain ⟨d, hd, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  have fresh := (behind row ⟨⟨(), 0, 0⟩, fun _ => (), key.1.2.app ((8⁻¹ : Fq) • up (0 : Vec 5 (ZMod 8)) - fun _ => (G : Fq))⟩ key.1.2 row_ok).1 ▸
    (PMF.mem_support_bind_iff _ _ (d, x)).2 ⟨d, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩⟩
  obtain ⟨x', hx', e⟩ := (PMF.mem_support_map_iff _ _ _).1 fresh
  obtain ⟨term, rfl⟩ := Prod.mk.inj e
  simp only [Setting.fresh, onItems, Birth.again, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx'
  obtain ⟨_, ⟨_, ⟨ξ, -, ω, -, rfl⟩, cores, -, rfl⟩, m, hm, u', -, hx'⟩ := hx'
  have arc : x'.items.1.arc () 0 = 0 := by rw [hx']; funext i; simp [Nonce.arc]
  have cells : row.cells d = some 0 := by
    obtain ⟨ε, he, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
    refine Local.cells_some.2 fun i => ?_
    have := boxInt_range he i
    rw [row_cell] at this ⊢
    have v : ((row.moved 0 + modq ε) i).val = ε i := val_of_int (by rw [moved_zero, zero_add]; rfl) (by omega) (by omega)
    exact ⟨fun z => by rw [z, show (-1 : Fq).val = 8380416 by decide] at v; omega, by simp only [Pi.zero_apply]; omega⟩
  refine May.seq ?_
  obtain ⟨z, z0, zc⟩ : ∃ z : Vec 6 Fq, z = 0 ∧ row.cells z = some 0 := ⟨0, rfl, cells_zero⟩
  obtain ⟨⟨o, N, B, X, U⟩, hr, draw, ⟨γ, d', out, rfl, dd⟩, seen, m1, b1⟩ := entries_reach (g := g) (key := key) hQ x' (hx' ▸ hm) arc z
  obtain ⟨d₁, d₀, v, cs, sm⟩ := entries_end (g := g) (key := key) hQ nil (.inr ⟨rfl, rfl⟩) _ hr
  simp only [if_neg one_ne] at sm
  dsimp only at draw out seen m1 b1 cs sm
  have dd' : d' = d := by rw [z0, add_zero] at dd; exact dd.trans term
  rw [zc, dd', cells] at out
  subst out
  have v0 : v = 0 := funext fun i => by
    have := congrFun (Option.some.inj (sm.seen.symm.trans seen)) i
    exact (ZMod.val_eq_zero _).1 (by exact_mod_cast (show (((v i).val : ℕ) : ℤ) = 0 from this))
  subst v0
  obtain ⟨c1, c0⟩ := Prod.mk.inj cs
  have round : honestRound ⟨![X.masks a₀ 1, nil.m], ![X.bits a₀ 1, nil.u], ![0, 0], ![d₁, nil.d]⟩ ![0, nil.cells] 0 = centre := by
    simp [honestRound, centre, nil]
  have shows := rest_shows (Q := Q) (g := g) hs msg (z := nil) ⟨Stock.key_short key_zero, cells_zero⟩ sm c0.symm c1.symm
  dsimp only at shows
  rw [round, draw] at shows
  have shows := shows t
  refine ⟨_, hr, May.seq ?_⟩
  obtain ⟨r, hr⟩ := PMF.support_nonempty (fixed (V := fun _ => Out) g ((rest nil 0 0 msg).serve (front Q key extra) (N, B, X, U)))
  obtain ⟨a, b⟩ := shows r hr
  have e : (x'.release + fun i => 8 * (X.masks a₀ 1).1 i + ((X.bits a₀ 1 i).val : ℤ)) = x'.release := funext fun i => by simp [m1, b1]
  rw [e] at b
  obtain ⟨⟨w, ψ, s⟩, t'⟩ := r
  obtain ⟨rfl, rfl, rfl⟩ : w = _ ∧ ψ = _ ∧ s = _ := by simpa only [Prod.mk.injEq] using b
  refine ⟨_, hr, _, (PMF.mem_support_pure_iff _ _).2 rfl, a, _, rfl, ?_⟩
  exact (congrArg (· True) valid).trans (PMF.pure_apply_self _)

end NunatakCores.Entries.Witness
