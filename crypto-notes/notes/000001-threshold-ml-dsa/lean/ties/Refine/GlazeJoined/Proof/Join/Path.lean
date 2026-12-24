import Refine.GlazeJoined.Proof.Join.Walked
import Refine.GlazeJoined.Proof.Join.Member
import Refine.MoulinUnaided.Proof.BoxesShape
import Refine.MoulinUnaided.Proof.Engine.Challenge
import MoulinUnaided.Proof.EngineWitness.Pad
import Moulin.Proof.Engine.FactsCong
/-! # A run that ends is a run of the model's party -/
noncomputable section
namespace Refine.GlazeJoined.Pooled.Join
open Classical Common _root_.Moulin
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request Form Abort
open _root_.Moulin.Engine (Setup Scene Got Cell Var)
open Refine.MoulinUnaided.Engine (slotted)
open _root_.Glaze.Game.Joined.OnEngine (Request)
set_option maxRecDepth 4000
variable {ε ω : Type} {G : Setup}

theorem slotted_at {m : ℕ} (f : Fin m → Cell → Fp) (k : Fin m) (c : Cell) : ∀ n, k.val < n → (slotted n f).getD (16384 * k.val + c.val) 0 = f k c
  | n + 1, h => by
    have := c.2
    rw [slotted, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← slotted]
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with e | lt
    · rw [List.getD_append_right _ _ _ _ (by rw [Met.slotted_len]; omega), Met.slotted_len, ← e, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact this), List.getElem_ofFn, Moulin.Engine.nth, dif_pos k.2]
    · rw [List.getD_append _ _ _ _ (by rw [Met.slotted_len]; omega), slotted_at f k c n lt]
theorem pad_named (H j) (s : Engine.Held G) (l a f z) :
    ∃ v, s.jointKey H j l a f z = s.jointKey H j l a f (Moulin.Engine.co (Moulin.Engine.padOf v)) := by
  obtain ⟨v, e⟩ := _root_.MoulinUnaided.Engine.Witness.padOf_onto (Moulin.Engine.poly 1 z)
  refine ⟨v, ?_⟩
  have same (y) : Moulin.Engine.cut 41 (y + Moulin.Engine.poly 1 z) = Moulin.Engine.cut 41 (y + Moulin.Engine.pos _ (Moulin.Engine.poly 1 z)) :=
    Moulin.Engine.cut_congr 41 ((Moulin.Engine.Cong.refl _ y).add (Moulin.Engine.cong_pos _ _).symm)
  simp only [Engine.Held.jointKey, Engine.poly_co, e, same]
theorem own_at {y : Party (Pooling ε ω) × Landed} {fs d i f} (c : Came y.1 y.2) (w : y.1.waiting = withFirst fs d)
    (old : ¬ y.1.ch.parties.IsNew y.1.ch.place) (hf : fs[i]? = some (Engine.field .listed f)) (lt : i < d.length) :
    y.2.entry i y.1.ch.place = d.getD i [] := by
  rw [c.own i (Engine.field .listed f) (by rw [w]; exact hf) trivial (List.mem_range.2 (not_le.1 old)) (.inl old), w]
  exact List.getD_append _ _ _ _ lt
theorem sits_same {r} {D E : Scene G} {j σ} (S : Sits r D j σ) (t : E.t = D.t) (L : E.L = D.L) : Sits r E j σ :=
  ⟨L ▸ S.layout, by unfold Engine.signers Scene.T; rw [t]; exact S.signers, by unfold Engine.signers; rw [t]; exact S.place⟩
theorem early (H j) (D : Scene G) (f l a f' z) : let s := ((Engine.Held.upload H j f D).1.jointKey H j l a f' z).1
    s.D.t = D.t ∧ s.D.L = D.L := by
  simp only [Engine.Held.upload, Engine.Held.jointKey, Engine.took, and_self]
theorem same_reads {E D : Scene G} (ht : E.t = D.t) (hL : E.L = D.L) :
    Engine.coin1 E = Engine.coin1 D ∧ Engine.projectionsIn E = Engine.projectionsIn D ∧ Met.lane E = Met.lane D ∧ E.share = D.share := by
  obtain ⟨s, t, L, V, c1, c2, n⟩ := E
  obtain ⟨s', t', L', V', c1', c2', n'⟩ := D
  cases ht; cases hL; exact ⟨rfl, rfl, rfl, rfl⟩
theorem fresh_eq (H j) (D : Scene G) (f) : (Engine.Held.upload H j f D).2.2 =
    slotted D.L.cts fun k => Moulin.Engine.cell (D.phase (Engine.drawnOf H (f.first 64) j 0) k) := by
  simp only [Engine.Held.upload]
theorem sends_one {r : Round} {fs y d e} (h : r = withFirst fs (y :: d)) (b : d = e) : e <+: r.data.drop 1 := by
  subst h b; exact ⟨_, rfl⟩
theorem sends_all {r : Round} {fs d e} (h : r = withFirst fs d) (b : d = e) : e <+: r.data.drop 0 := by
  subst h b; exact ⟨_, rfl⟩
theorem sent_pr (D : Scene G) (j m pr e) (h : e ≠ .multiply) : Engine.sent D j m 0 e = Engine.sent D j m pr e := by
  cases e <;> first | exact absurd rfl h | simp only [Engine.sent]
theorem lattice_up (H j) (D : Scene G) (a b c S i f) : ((Engine.lattice H j D a b).upload c S i f).2.1 =
    Engine.sent { D with s := Engine.strOf H c } j (Scene.first { D with s := Engine.strOf H c } (Engine.drawnOf H (f.first 64) j 0)) 0 .upload := rfl
theorem keeps {H j} {s s₃ s₄ s₅ s₆ : Engine.Held G} {l a t f b sh l' a' t' f' w b' l₆ a₆ t₆ b₈}
    (h₃ : s.multiply H j l a t f = .ok (s₃, b, sh)) (h₄ : s₃.projected l' a' = .ok s₄) (h₅ : s₄.commit H j t' f' w = .ok (s₅, b'))
    (h₆ : s₅.respond H j l₆ a₆ t₆ = .ok (s₆, b₈)) :
    s₃.D.t = s.D.t ∧ s₃.D.L = s.D.L ∧ s₃.D.c1 = Engine.coin1 s.D (t.stream H) ∧ s₄.pr = Engine.projectionsIn s₃.D l' a' ∧
      s₅.D = { s₃.D with c2 := (Engine.linkWeights (t'.stream H), 0), lane := fun i => w (t'.stream H (12 + i) 0) } ∧
      s₆.γ = Engine.challengeOf (t₆.stream H 0 0) := by
  obtain ⟨_, -, h₃⟩ := bound h₃; obtain ⟨_, -, h₃⟩ := bound h₃; obtain ⟨_, -, h₄⟩ := bound h₄
  obtain ⟨_, -, h₅⟩ := bound h₅; obtain ⟨_, -, h₆⟩ := bound h₆
  cases h₃; cases h₄; cases h₅; cases h₆
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
attribute [local irreducible] shownSlots in
theorem composed : Composed := by
  intro G D₀ j σ H O p q tr y₉ l₉ x μ r _ fits S party sg pl start own th hl last D
  obtain ⟨w₄, hq, ends⟩ := ended last hl
  have S' : Sits r D j σ := sits_same S rfl rfl
  obtain ⟨lt, at'⟩ := List.getElem?_eq_some_iff.1 S.place
  have len : σ.signers.length = (Engine.signers D₀).length := by rw [S.signers.1, List.length_map]
  have old : ¬ p.ch.parties.IsNew p.ch.place := by rw [Parties.IsNew, sg, pl, len]; omega
  have idx : (Engine.signers D).idxOf j = p.ch.place := by
    rw [pl, ← at']; exact (Finset.sort_nodup _ _).idxOf_getElem _ _
  obtain ⟨w, up, key, mul, prog, list, tossed, link, two, com, three, res, rfl, t₁, t₂, t₃, f₁, f₂, f₃, f₆, pad, s₃, s₄, s₅, s₆, b₃, sh, b₆, b₈, y₁, y₂,
    trp, s, s', ch, fs, toss, ⟨m₃, m₄, m₅, m₆, m₈⟩, ⟨a₁, a₂, a₃, a₆, a₈⟩, ⟨rfl, took, cp, cs, cl⟩, out, μ₁, μ₂, μ₃, μ₄, lam, entry, go, same, sent, got,
    ⟨p₁, p₂, p₃, p₄⟩, ⟨q₁, q₂, q₃⟩, rfl, lenc, own', echoed⟩ := trace party old start own th hq
  refine ⟨w, up, key, mul, prog, list, tossed, link, two, com, three, res, rfl, ?_⟩
  let s₁ := Engine.Held.upload O j f₁ D
  let sums := link.2.values P 0
  obtain ⟨v, hv⟩ := pad_named O j s₁.1 up.2 1 f₂ (Engine.padOf pad)
  replace m₃ : (s₁.1.jointKey O j up.2 1 f₂ _).1.multiply O j key.2 1 t₁ f₃ = _ := m₃
  replace a₂ : _ ∧ key.1.waiting = withFirst _ (y₂ :: (s₁.1.jointKey O j up.2 1 f₂ _).2) ∧ _ := a₂
  rw [hv] at m₃ a₂
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := keeps m₃ m₄ m₅ m₆
  have was := early O j D f₁ up.2 1 f₂ (Moulin.Engine.co (Moulin.Engine.padOf v))
  rw [(same_reads was.1 was.2).1] at k3
  replace k1 : s₃.D.t = D.t := k1.trans was.1
  replace k2 : s₃.D.L = D.L := k2.trans was.2
  obtain ⟨-, e2, e3, e4⟩ := same_reads k1 k2
  rw [e2] at k4
  have S₃ : Sits r s₃.D j σ := sits_same S' k1 k2
  obtain ⟨c₃, hc₃⟩ := Engine.challenges (t₃.stream O 0 0)
  let y := readMod P (mul.2.own.getD 0 [])
  let places := held r σ.place σ.signers.length
  let blank (b : Moulin.Engine.Body G) (h : Fin 192 → Cell → Fp) (c : Moulin.Engine.Coins G) : Got G := ⟨b, h, 0, c, 0, none⟩
  let g (c : Moulin.Engine.Coins G) : ℕ → Got G
    | 1 => blank { ring := Engine.got D up.2 1 .upload } v default
    | 2 => blank { ring := Engine.got D key.2 1 .jointKey } 0 (s₃.D.c1, default)
    | 3 => blank { ring := s₃.D.V, pr := s₄.pr, cells := cells r (mul.2.values P 0) }
        (fun n c => y.getD (places.idxOf (16384 * n.val + c.val)) 0) default
    | 5 => blank {} 0 c
    | 6 => blank { ring := Engine.got D com.2 0 .commit } 0 default
    | 7 => blank {} 0 ((default : Moulin.Engine.Coins G).1, (default : Moulin.Engine.Coins G).2.1, c₃)
    | _ => blank { ring := Engine.got D res.2 0 .respond } 0 default
  let f : ℕ → Stream | 1 => f₁ | 2 => f₂ | 3 => f₃ | _ => f₆
  let t : ℕ → Wire.Coin | 1 => t₁ | 2 => t₂ | _ => t₃
  let l : ℕ → Landed | 1 => up.2 | 2 => key.2 | 3 => mul.2 | 6 => com.2 | _ => res.2
  let a : ℕ → ℕ | 1 => 1 | 2 => 1 | _ => 0
  let b : ℕ → List Bytes
    | 1 => s₁.2.1 | 2 => (s₁.1.jointKey O j up.2 1 f₂ (Moulin.Engine.co (Moulin.Engine.padOf v))).2 | 3 => b₃ | 6 => b₆ | _ => b₈
  have long₆ : 36 < b₆.length := by
    obtain ⟨_, -, e⟩ := bound m₅; cases e; simp [Engine.sent]
  have long₈ : 0 < b₈.length := by
    obtain ⟨_, -, e⟩ := bound m₆; cases e; simp [Engine.sent]
  have ran (c) : Engine.Ran O j D f l a t (g c) (out.weighed lam sums) s₃ s₅ b s.products :=
    ⟨fun _ _ => Engine.in_elem (.inr (.inl rfl)) _ _, rfl, rfl, s₄, s₆, m₃, m₄, m₅, m₆, m₈,
      by rw [idx, ← a₁.2.2.2]; exact own_at (i := 1) a₁.1 a₁.2.1 (by rw [a₁.2.2.1, a₁.2.2.2]; exact old) rfl (by simp [lattice_up, Engine.sent]),
      by rw [idx, ← a₆.2.2.2]; exact own_at (i := 36) a₆.1 a₆.2.1 (by rw [a₆.2.2.1, a₆.2.2.2]; exact old) rfl long₆,
      by rw [idx, ← a₈.2.2.2]; exact own_at (i := 0) a₈.1 a₈.2.1 (by rw [a₈.2.2.1, a₈.2.2.2]; exact old) rfl long₈,
      rfl, rfl, rfl, rfl, rfl, rfl, hc₃.symm.trans k6.symm, rfl⟩
  let opened := cells r (mul.2.values P 0)
  have ct : D.L.cts = cts r := by rw [S'.layout]; exact if_pos trivial
  have prs : D.L.pairs.length = r.pairs.length := by rw [S'.layout]; simp [Request.layout]
  have hy : y.length = places.length := by
    obtain ⟨z, hz⟩ := a₃.1.form
    rw [a₃.2.1, a₃.2.2.1, a₃.2.2.2] at hz
    refine own_len (f := Engine.field _ _) ?_ hz
    have lt' : σ.place < σ.signers.length := len ▸ lt
    simp only [Field.own, Engine.field, Parties.places, sg, pl, List.mem_range, lt', if_true]
    rw [List.getD_eq_getElem _ _ (by simpa using lt'), List.getElem_map, List.getElem_range]
  obtain ⟨τ, m, t1, t2, b1, b2, b3, b6, b8, path⟩ := Engine.on_path G O j D f l a t (g default) (out.weighed lam sums) s₃ s₅ b s.products (ran default)
  have hs : s.products.length = 16384 * r.pairs.length := by rw [t2, Met.slotted_len, prs]
  have agree (z) (hz : Inside r z) : τ z = (s₁.2.2 ++ s'.products).getD (placeOf r z) 0 := by
    have l₁ : s₁.2.2.length = 16384 * cts r := (Met.slotted_len ..).trans (by rw [ct])
    rcases z with ⟨k, n⟩ | ⟨k, n⟩
    · have := n.2
      have hz : k.val < cts r := hz
      rw [placeOf, List.getD_append _ _ _ _ (by rw [l₁]; dsimp only; omega), t1]
      rw [fresh_eq, slotted_at _ k n _ (ct ▸ hz), show f 1 = f₁ from rfl]
    · have hz : k.val < r.pairs.length := hz
      rw [placeOf, List.getD_append_right _ _ _ _ (by rw [l₁]; dsimp only; omega), l₁,
        show 16384 * (cts r + (k, n).1.val) + (k, n).2.val - 16384 * cts r = 16384 * k.val + n.val by dsimp only; omega,
        handed (g := g default 3) S₃ rfl cp (cl.trans pl) (cs ▸ sg) hs hy (fun _ _ => rfl) took k n hz,
        t2, slotted_at _ k n _ (prs ▸ hz), sub_add_cancel]
  let got' (z : List Fp) : Got G := blank { vals := z } 0 default
  let gs : List (Got G) := trp.map fun z => got' z.2
  have hgs : gs.map (·.body.vals) = trp.map (·.2) := by simp only [gs, List.map_map]; rfl
  rw [pl] at go
  have lens := run_lengths go
  have long := goes_extended go lam sums (by rw [lens.1]; exact lenc.ge)
  rw [asModel' r G] at long
  obtain ⟨o, h, seen, ms', e₀, kept, hms, few, vals, shows⟩ := walk_path (D := s₃.D) (j := j) (τ := τ) (given := 0) (s₀ := first r opened) _
    ((program_tame fits opened).mono (fun _ hf => sits_share S₃ agree hf) _) _ [] ⟨0, 0, []⟩ _ _ (by simp; rfl) long (gs ++ [got' [], got' lam, got' sums])
    (by rw [List.map_append, List.map_append, hgs]; rfl)
  rw [List.length_nil, Nat.zero_add] at few
  obtain ⟨woven', weighed⟩ := Prod.mk.inj e₀
  rw [List.map_append, List.map_eq_append_iff] at hms
  obtain ⟨ms, last3, rfl, hms, h3⟩ := hms
  obtain ⟨ma, mb, mc, rfl⟩ := List.length_eq_three.1 (show last3.length = 3 by simpa using congrArg List.length h3)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h3
  rw [List.zip_append (by rw [← List.length_map (f := (·.body.vals)), hms]; simp [gs])] at shows
  let n := (shownSlots r).length
  let wt (i : Fin 3) := let u := Moulin.Engine.nth (filled P (n + seen.length) (t₂.stream O (12 + i) 0))
    Sum.elim (fun z => u ((shownSlots r).idxOf z)) fun i : Fin 2097152 => u (n + i)
  let c : Moulin.Engine.Coins G := ((default : Moulin.Engine.Coins G).1, (Engine.linkWeights (t₂.stream O), wt), (default : Moulin.Engine.Coins G).2.2)
  have weights (i : Fin 3) : Met.lane s₃.D (wt i) opened seen = Met.read (first r opened ++ seen) (t₂.stream O (12 + i) 0) :=
    (lanes S₃ opened _ few).symm
  let k : Moulin.Engine.Kept G := ⟨τ, 0, some o, h, opened, seen, 0⟩
  let n₅ : Moulin.Engine.Sent G := { echo := some .two, coin := some c }
  have between : Engine.Between j (g default) s₃ s₅ τ (ms.zip gs ++ [(ma, got' []), (mb, got' lam), (mc, got' sums)] ++ [(n₅, g c 5)]) k := by
    refine ⟨wt, ?_⟩
    rw [Met.lanes.1, show Moulin.Engine.program s₃.D.L (g default 3).body.cells (g default 3).g = r.program opened by
      rw [S₃.layout]; exact if_pos trivial]
    refine Engine.Path.step shows (Engine.tossed c (Engine.Path.step (t := [_]) (t' := []) (a := c) (.send _ (.ret _)) ?_))
    have e : ({ s₅.D with c2 := (s₅.D.c2.1, wt) } : Scene G) = { s₃.D with c2 := c.2.1, lane := fun i => Met.lane s₃.D (wt i) opened seen } := by
      rw [k5, funext weights, weighed]
    rw [e]
    exact .ret _
  refine ⟨t, f, fun i => if i = 5 then n₅ else m i, g c, ms, gs, (ma, got' []), (mb, got' lam), (mc, got' sums), k, o, ?_, toss.1, toss.2.1, toss.2.2, path _ _ between,
    ⟨?_, ?_, ?_, ?_, ?_, List.forall₂_map_right_iff.1 (hms ▸ sent), h3.1, h3.2.1⟩,
    ⟨rfl, rfl, k3, rfl, k4, fun _ _ => rfl, hgs.trans got.symm, rfl, rfl, fun i => e3 ▸ weights i, ?_, rfl, hc₃.symm, rfl⟩, echoed, rfl, ?_⟩
  · simp only [List.forall_mem_cons] at fs ⊢
    exact ⟨fs.1, fs.2.1, fs.2.2.1, fs.2.2.2.1, fun _ h => (List.not_mem_nil h).elim⟩
  · exact sends_one a₁.2.1 (b1.trans (sent_pr _ _ _ _ _ nofun))
  · exact sends_one a₂.2.1 (b2.trans (sent_pr _ _ _ _ _ nofun))
  · exact sends_all a₃.2.1 b3
  · exact sends_all a₆.2.1 (b6.trans (sent_pr _ _ _ _ _ nofun))
  · exact sends_all a₈.2.1 (b8.trans (sent_pr _ _ _ _ _ nofun))
  · refine vals.trans ?_
    rw [List.map_nil, List.nil_append, List.flatMap_append, List.flatMap_append, List.flatMap_congr fun z hz => (same z hz ▸ List.take_length),
      List.flatMap_def, ← got, ← List.flatMap_def]
    have : (linked lam out.e out.mu).length = sums.length := by simp only [linked, List.length_map, List.length_range]; exact lens.1.trans lenc.symm
    simp [this, sums]
  · have u : o.held.map (D.share j τ) = woven out := by
      rw [woven', ← e4]
      exact kept.symm
    show Passes _ _ _ _ _ _ (coinsOf r (o.held.map (D.share j τ))) (masksOf r (o.held.map (D.share j τ))) _ _ _ lam mc.body.vals x
    rw [u, (unwoven lens).1, (unwoven lens).2, h3.2.2, ends _ own']
    exact passes (by rw [lens.1, lens.2]; rfl) p₁ p₂ p₃ p₄ q₁ q₂ q₃
end Refine.GlazeJoined.Pooled.Join
