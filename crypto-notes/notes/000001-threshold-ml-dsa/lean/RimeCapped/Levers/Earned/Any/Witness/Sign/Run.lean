import RimeCapped.Levers.Earned.Any.Witness.Sign.Relay
import RimeCapped.Levers.Witness.Any.Signs
/-! # The honest run after sessions that earn -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit.Earns
open Classical Finset Function Real Common Levers.Row RimeCapped.Wit
open RimeEarned (Price Purse)
open Earned.AnySet (party plainChance)
open Earned.AnySet.Wit (next warm relayed later Whole carried)
open RimeCapped.Any.Wit (centre_cast nearest_zero)
open Levers.Wit (pick_all)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {G : Sharing} {α β : Type} {pr : Price} {D : Any.Draws G} {O : Ora D} {key : Key G} {P : Plan G} {W W' : World G} {s s' : Any.State G} {msg : Bytes} {n N : ℕ}

/-- The state of the holders after n sessions have passed Open, with c responses of each honest signer. -/
structure Warm (P : Plan G) (msg : Bytes) (n c : ℕ) (s : Any.State G) : Prop where
  (key : s.key = some P.t) (gid : s.gid = some P.gid) (length : s.sessions.length = n * #P.S.honest)
  whole : ∀ x ∈ s.sessions, x.2 ≠ .gone
  books : ∀ i, if i ∈ P.S.honest then (s.books i).res = c ∧ (s.books i).att = n * G.ρ.K else (s.books i).res = 0
  approved : ∀ m ∈ s.approved, m = msg
theorem Warm.start (w : Warm P msg n 0 s) (h : P.shown = key.shown) : Start key (next P n) (s, keyed P.t P.gid) := ⟨h, w.key, w.gid, w.length, rfl⟩
theorem Warm.low (w : Warm P msg n 0 s) (l) : let b := World.books (next P n) (s, keyed P.t P.gid) l; b.res = 0 ∧ b.att ≤ n * G.ρ.K := by
  unfold World.books World.side
  split_ifs with k
  · exact ⟨rfl, Nat.zero_le _⟩
  · have := w.books (P.S.at l); rw [if_pos (show P.S.at l ∈ P.S.honest from mem_honest.2 k)] at this; exact ⟨this.1, this.2.le⟩
/-- One more session has passed Open, and no state is lost. -/
theorem Warm.more (w : Warm P msg n 0 s) {t ap fl c} (F : Frame (next P n) s s' ap fl) (hap : ∀ m, ap m → m = msg)
    (len : s'.sessions.length = (next P n).first + #P.S.honest) {u : Fin G.ρ.T → Any.Session G} {b : Fin G.ρ.T → Books G.ρ}
    (has : ∀ l, World.Has (next P n) (s', t) l (u l) (b l)) (ne : ∀ l, u l ≠ .gone)
    (hb : ∀ l, let b₀ := World.books (next P n) (s, keyed P.t P.gid) l; (b l).res = b₀.res + c ∧ (b l).att = b₀.att + G.ρ.K) : Warm P msg (n + 1) c s' := by
  have at' l (k : P.S.at l ∉ G.C.1) : Has s' P.t P.gid ((next P n).number l) (P.S.at l) (u l) (b l) := by
    have := has l; rwa [World.Has, World.side, if_neg (show (next P n).S.at l ∉ _ from k)] at this
  refine ⟨F.key.trans w.key, F.gid.trans w.gid, len.trans (Nat.succ_mul ..).symm, fun x hx => ?_, fun i => ?_,
    fun m hm => ((F.approved m).1 hm).elim (w.approved m) (hap m)⟩
  · obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem hx
    by_cases c : k < (next P n).first
    · exact w.whole _ (List.mem_of_getElem? ((F.old k c).symm.trans (List.getElem?_eq_getElem lt)))
    obtain ⟨l, hl, e⟩ := surj_on_of_inj_on_of_card_le (s := {m | P.S.at m ∉ G.C.1}) (t := Ico (next P n).first ((next P n).first + #P.S.honest))
      (fun l _ => (next P n).number l) (fun l hl => mem_Ico.2 ⟨le_number (mem_filter.1 hl).2, len ▸ (List.getElem?_eq_some_iff.1 (at' l (mem_filter.1 hl).2).session).1⟩)
      (fun l l' hl hl' e => number_inj (iff_of_false (mem_filter.1 hl).2 (mem_filter.1 hl').2) e) (by rw [card_holders]; simp) k (mem_Ico.2 ⟨not_lt.1 c, len ▸ lt⟩)
    have := (at' l (mem_filter.1 hl).2).session
    rw [← e, List.getElem?_eq_getElem lt] at this
    rw [Option.some.inj this]; exact ne l
  · have old := w.books i
    split_ifs at old ⊢ with k
    · obtain ⟨l, rfl, q⟩ := exists_at_honest k
      have := hb l
      rw [World.books, World.side, if_neg (show (next P n).S.at l ∉ _ from q)] at this
      rw [(at' l q).books, this.1, this.2, Nat.succ_mul]
      exact ⟨by rw [show ((s.books ((next P n).S.at l)).res) = 0 from old.1, zero_add], congrArg (· + _) old.2⟩
    · rw [F.books i k, old]
variable (commits : ∀ i tk, O.commit i P.a.2 P.gid tk ≠ none) (room : ∀ b : Books G.ρ, b.att ≤ N * G.ρ.K → Room b)
include commits room
theorem Warm.goes (w : Warm P msg n 0 s) (le : n ≤ N) : ¬ Stopped O (next P n) (s, keyed P.t P.gid) W' := fun st => by
  rcases st.why with ⟨l, tk, k⟩ | ⟨⟨l, k⟩, -⟩
  exacts [commits _ _ k, k (room _ ((w.low l).2.trans (Nat.mul_le_mul_right _ le)))]
theorem warmed (h : P.shown = key.shown) (le : n ≤ N) {v} (c : Can O.rel ((warm D P msg n).serve (Any.answer D P.a key) (keyed P.t P.gid)) (v, s)) : Warm P msg n 0 s := by
  induction n generalizing s with
  | zero => cases c; exact ⟨rfl, rfl, (Nat.zero_mul _).symm, nofun, fun i => by simp [Books.empty], nofun⟩
  | succ n ih =>
    rw [warm, serve_seq] at c
    obtain ⟨⟨_, s₁⟩, c₁, c⟩ := can_bind.1 c
    rw [serve_seq] at c
    obtain ⟨⟨⟨o, t⟩, s₂⟩, c₂, c⟩ := can_bind.1 c
    cases c
    have w := ih (by omega) c₁
    rcases reveals_ends (W' := (_, t)) (w.start h) c₂ with ⟨-, st⟩ | ⟨B, -, sh⟩
    · exact absurd st (w.goes commits room (by omega))
    · exact w.more sh.frame (fun _ k => k.1) sh.length sh.has (fun _ => nofun) fun _ => ⟨rfl, rfl⟩
/-- The last session gives a signature at a released input. -/
theorem signed (h : P.shown = key.shown) (hT : 1 ≤ G.ρ.T) (hQ : 0 < G.ρ.Q ∧ 1 ≤ G.ρ.ns) (w : Warm P msg N 0 s)
    (flags : ∀ B : Begun O (next P N), ∃ j, ∀ l, (B.ready (muOf O (next P N) msg) l key j).isSome)
    (passes : ∀ (B : Begun O (next P N)) j x I r l, B.Lives j x I r → let k := PK.of P.a P.t
      let z := ∑ l, (B.Y l j).1 + scale (O.ch (O.mu k msg) (B.w j I r l) - G.ρ.fixed) (total key).1
      size z < 2 ^ 19 ∧ given O 55 k msg (B.w j I r l) (G.ρ.off (P.a, P.t) P.file x (beta (B.lo j)) + z) ≠ none)
    {o t} (c : Crewed O key (next P N) (session D (next P N) 55 msg).run (s, keyed P.t P.gid) o (s', t)) :
    Warm P msg (N + 1) 1 s' ∧ msg ∈ s'.approved ∧ ∃ w z, given O 55 (.of P.a P.t) msg w z = o ∧ o ≠ none ∧ Released s'.flags (O.mu (.of P.a P.t) msg ++ w1Encode w) := by
  obtain ⟨g, c₁, e₂⟩ := session_split c
  rcases gather_ends (w.start h) c₁ with ⟨-, st⟩ | ⟨B, fl, ⟨-, k⟩ | ⟨j, -, rd, A, rfl⟩⟩
  · exact absurd st (w.goes commits room le_rfl)
  · exact absurd ⟨_, dif_pos (flags B), fun l => ⟨(flags B).choose_spec l, may_open hQ.2 ((w.low l).1 ▸ hQ.1) _⟩⟩ k
  obtain ⟨x, I, r, k, L, a, rfl⟩ := A.lives hT
  obtain ⟨short, p⟩ := passes B j x I r k L
  rw [Option.bind_some, L.aimed, a, Option.bind_some, Option.bind_some] at e₂
  dsimp only at e₂
  rw [responses_sum, plain_sum hT] at e₂
  replace e₂ := e₂.trans (congrArg (fun z => given O 55 (.of P.a P.t) msg (B.w j I r k) (G.ρ.off (P.a, P.t) P.file x (beta (B.lo j)) + z)) (centre_cast short))
  have ne := honest_nonempty hT P.S
  have mem i (hi : i ∈ P.S.honest) : (i, P.S, B.last (muOf O (next P N) msg), j, muOf O (next P N) msg ++ w1Encode (B.w j I r k)) ∈ s'.flags := by
    obtain ⟨l, rfl, k⟩ := exists_at_honest hi
    exact (fl.frame.flags _).2 (.inr ⟨l, k, mem_flagsOf.2 ⟨j, _, A.ready l, rfl⟩⟩)
  exact ⟨w.more fl.frame (fun _ k => k.1) fl.length A.has (fun _ => nofun) fun _ => ⟨rfl, rfl⟩, (fl.frame.approved _).2 (.inr ⟨rfl, ne⟩), _, _, e₂.symm, e₂ ▸ p,
    _, mem _ ne.choose_spec, rfl, mem⟩
omit commits room
theorem Warm.whole' {c} (w : Warm P msg n c s) : Whole (fun i => if i ∈ P.S.honest then c else 0) s :=
  ⟨w.whole, fun i => by have := w.books i; dsimp only; split_ifs at this ⊢; exacts [this.1.le, this.le]⟩
variable {a : Rho × Mat} {checks : Any.Checks G} {gid : Dig} {F : Bytes} {S : Signers G} {i₀ : Party G}
/-- The whole run with earned responses, and then code f that only reads oracles. -/
theorem ran (d : O.dom = .univ) (hP : P = ⟨a, key.shown, image a.2 (total key), gid, F, S, 0⟩) (commits : ∀ i tk, O.commit i P.a.2 P.gid tk ≠ none)
    (room : ∀ b : Books G.ρ, b.att ≤ N * G.ρ.K → Room b) (hT : 1 ≤ G.ρ.T) (hQ : 0 < G.ρ.Q ∧ 1 ≤ G.ρ.ns) (ns : G.ρ.ns = G.ρ.K) (one : 1 ≤ pr.cap)
    (rich : pr.D ≤ min pr.C (N * G.ρ.K)) (flags : ∀ B : Begun O (next P N), ∃ j, ∀ l, (B.ready (muOf O (next P N) msg) l key j).isSome)
    (passes : ∀ (B : Begun O (next P N)) j x I r l, B.Lives j x I r → let k := PK.of P.a P.t
      let z := ∑ l, (B.Y l j).1 + scale (O.ch (O.mu k msg) (B.w j I r l) - G.ρ.fixed) (total key).1
      size z < 2 ^ 19 ∧ given O 55 k msg (B.w j I r l) (G.ρ.off (P.a, P.t) P.file x (beta (B.lo j)) + z) ≠ none)
    {f : Forgery → Lead D Forgery} {g : Forgery → Forgery} (hf : ∀ σ ≠ nothing, Reads O (f σ) (g σ)) :
    ∃ σ s p, Can O.strict ((relayed D i₀ (fun x => Earned.AnySet.Wit.honest D N gid F S msg x >>= f) (a, key.shown, checks)).serve (party pr D a key) Earned.AnySet.start) (g σ, s, p) ∧ p.copies = 0 ∧
      Warm P msg (N + 1) 1 s ∧ msg ∈ s.approved ∧ ∃ w z, given O 55 (.of P.a P.t) msg w z = some σ ∧ Released s.flags (O.mu (.of P.a P.t) msg ++ w1Encode w) := by
  have h : P.shown = key.shown := by rw [hP]
  have ea : P.a = a := by rw [hP]
  let q₁ : Lead D (Vec 6 Fq) := dealt D (others (a, key.shown, checks)) gid >>= fun t => (fun _ => t) <$> warm D ⟨a, key.shown, t, gid, F, S, 0⟩ msg N
  let q₂ (t : Vec 6 Fq) : Lead D Forgery := let P : Plan G := ⟨a, key.shown, t, gid, F, S, 0⟩
    crewed D (next P N) (session D (next P N) 55 msg).run >>= fun r => f (r.1.getD nothing)
  have split : Earned.AnySet.Wit.honest D N gid F S msg (a, key.shown, checks) >>= f = q₁ >>= q₂ := by simp only [Earned.AnySet.Wit.honest, q₁, q₂, bind_assoc, bind_map_left]
  obtain ⟨⟨t, s₁⟩, c₁⟩ := can_exists O.strict_total (q₁.serve (Any.answer D a key) Any.Wit.start)
  have c := can_dealt (loosen d c₁)
  rw [image_total] at c
  dsimp only at c
  rw [serve_map, ← hP] at c
  obtain ⟨⟨_, s₁'⟩, c, e⟩ := can_map.1 c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have w₁ : Warm P msg N 0 s₁ := warmed (v := ()) commits room h le_rfl (by subst hP; exact c)
  obtain ⟨⟨v, s₂⟩, c₂⟩ := can_exists O.strict_total ((q₂ (image a.2 (total key))).serve (Any.answer D a key) s₁)
  have c := loosen d c₂
  simp only [q₂, ← hP, serve_seq] at c
  obtain ⟨⟨⟨o, t⟩, s₃⟩, c, c'⟩ := can_bind.1 c
  obtain ⟨w₂, ap, w, z, e, ne, rel⟩ := signed (s' := s₃) (o := o) (t := t) commits room h hT hQ w₁ flags passes (by subst hP; exact c)
  obtain ⟨σ, rfl⟩ := Option.ne_none_iff_exists'.1 ne
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hf σ (given_ne e)).eq _ _ _ _ c')
  obtain ⟨p₁, o₁, K₁, r₁⟩ := carried (pr := pr) (i₀ := i₀) (p := .empty) (o := []) ns one c₁ w₁.whole' ⟨rfl, rfl, fun _ _ => (Nat.min_zero _).symm, fun _ k => absurd rfl k, rfl⟩
    fun i => by simp
  obtain ⟨p₂, o₂, K₂, r₂⟩ := carried (i₀ := i₀) ns one c₂ w₂.whole' K₁ fun i => by
    have := w₁.books i
    split_ifs at this ⊢
    · exact ⟨le_rfl, fun _ => this.2 ▸ rich⟩
    · simp
  refine ⟨σ, s₂, p₂, ?_, K₂.copies, w₂, ap, w, z, e, rel⟩
  rw [relayed, split, serve_map, serve_seq, serve_seq]
  exact can_map.2 ⟨_, can_bind.2 ⟨_, r₁, r₂⟩, rfl⟩

/-- On the matrix 0, with the key, nonces, refinements, pads, tags and masks 0 and a constant hash, all checks pass, the honest run signs, and the bet wins. -/
theorem zero_signs {κ : Choice} {ℓ : ℕ} (F' : Any.Fit G κ ℓ) (grid : G.stock = false) (k₁ : 0 ≤ κ.piece) (k₂ : 0 < κ.nonce) (k₃ : 0 ≤ κ.finer) (k₄ : 0 < κ.d0) (k₅ : κ.d0 ≤ G.ρ.M⁻¹)
    {y : G.ρ.Places × Challenge} (hy : y.2 + G.ρ.fixed ∈ fits G.ρ) (check : G.check 0 fun _ => some y) {keys I o} (J : 0 < G.ρ.J)
    (sets : places (ρ := G.ρ) 0 0 keys = some I) (fit : G.ρ.Fits (sampleInBall o)) (admits : G.ρ.admits I (sampleInBall o - G.ρ.fixed))
    (hg : (G.ρ.g : ℕ) ≤ G.ρ.G) (moves : ∀ n, (∀ p, G.ρ.moves I 0 n p ∈ ({0, -1} : Finset (ZMod 16))) ∧ #{p | G.ρ.moves I 0 n p ≠ 0} ≤ 55)
    (short : ∀ e, size (G.ρ.off ((0, 0), 0) F e 0) < 524288 - 196) (room : ∀ b : Books G.ρ, b.att ≤ 3 * G.ρ.K → Room b) (hQ : 0 < G.ρ.Q) (ns : G.ρ.ns = G.ρ.K)
    (one : 1 ≤ pr.cap) (rich : pr.D ≤ min pr.C (3 * G.ρ.K)) : ∃ D : Any.Draws G, D.Near κ ∧ ∀ i₀ gid S msg, 0 < Earned.AnySet.Wit.signs pr D i₀ 3 gid F S msg ∧
      ∀ msg' ≠ msg, 0 < plainChance pr D .approval (relayed D i₀ (later D gid F S msg msg')) := by
  have R := F'.row.1
  obtain ⟨D, near, s, s', key, checks, h₀, h₁, v₂, m₂, h₂⟩ := samplers_strong G κ k₁ k₂ k₃ k₄ {0}
  refine ⟨D, near, fun i₀ gid S msg => ?_⟩
  let a : Rho × Mat := (0, 0)
  obtain ⟨v₀, m₀, h₀⟩ := h₀ a.2 0 (mem_singleton_self _) (Levers.Wit.zero_nonce R a.2)
  obtain ⟨v₁, m₁, h₁⟩ := h₁ 0 (mem_singleton_self _) a.2 (fun _ => some 0) (Levers.Wit.zero_finer R a.2)
  obtain ⟨u₀, m₃⟩ := (residue G.ρ.k).support_nonempty
  let O : Ora D := ⟨fun _ => o, fun
    | .token .. | .view .. | .view2 .. | .view3 .. | .tag .. | .mask .. | .file .. | .seeds _ => 0 | .low .. | .high .. => (0, some 0)
    | .order .. => keys | .draw _ u _ => ![v₀, v₁, v₂] u | .rank .. => u₀, 0, 0, .univ⟩
  have pd {γ : Type} [Fintype γ] [Nonempty γ] (v : γ) : (0, some v) ∈ (padded (pure false) γ).support := by
    simp only [padded, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, by simp, false, rfl, v, by simp, rfl⟩
  have f : O.Fits := fun c => by
    cases c with
    | low => rw [Any.Cell.law, s]; exact pd _
    | high => rw [Any.Cell.law, s']; exact pd _
    | draw _ u _ => fin_cases u; exacts [m₀, m₁, m₂]
    | rank => exact m₃
    | _ => exact PMF.mem_support_uniformOfFintype _
  have mk := key 0 0 (fun _ => (zero_exact F' grid).1) (zero_exact F' grid).2
  have mc := checks (fun _ _ => some y) fun _ _ => ⟨y, rfl, hy⟩
  have pass : (Key.of 0 0 : Key G).Passes fun _ _ => some y := fun i _ S _ => (rest_zero i S).symm ▸ check
  obtain ⟨n, K, -⟩ := R.sizes
  have t : total (Key.of 0 0 : Key G) = 0 := by simp only [total, piece_zero, nearest_zero, sum_const_zero]
  let P₀ : Plan G := ⟨a, (Key.of 0 0 : Key G).shown, 0, gid, F, S, 0⟩
  let P := next P₀ 3
  have Y (B : Begun O P) l j : B.Y l j = 0 := Option.some.inj ((B.hY l j).symm.trans h₀)
  have Z {B : Begun O P} {j e v r} (L : B.Lives j e v r) l : r l = 0 := Option.some.inj ((L.2.2 l).symm.trans (Y B l j ▸ h₁ v.2))
  have st (B : Begun O P) j e : B.sets j e = some (0, I) := by
    have z β : G.ρ.offsets (a, 0) F e β = 0 := by simp only [offsets, a, app_zero_mat, Levers.Wit.high_zero, scale_zero, sub_zero]
    rw [Begun.sets, B.low_sum]
    simp only [offer, show P.a = a from rfl, show P.file = F from rfl, show P.t = 0 from rfl, z, Y, Common.image_zero, Levers.Wit.index_zero, low_zero, sum_const_zero]
    exact congrArg (Option.map _) sets
  have pos {B : Begun O P} {j e r} (L : B.Lives j e (0, I) r) : B.pos j (0, I) r = 0 := by
    simp only [Begun.pos, Y, Z L, Common.image_zero, Levers.Wit.index_zero, Levers.Wit.steps_zero, sum_const_zero, Levers.Wit.position_zero]
  have run {f' g} (hf) := ran (pr := pr) (O := O) (P := P₀) (N := 3) (msg := msg) (key := Key.of 0 0) (a := a) (checks := fun _ _ => some y) (gid := gid) (F := F) (S := S) (i₀ := i₀)
    (f := f') (g := g) rfl (by rw [t, Common.image_zero]) (fun _ _ => commit_ne f ⟨s, s'⟩ (fun _ _ => congrArg Option.isSome h₀) _ _ _) room F'.sizes.1 ⟨hQ, n⟩ ns one rich
    (fun B => by
      obtain ⟨e, v, r, L⟩ := B.lives (j := ⟨0, n.trans K⟩) ⟨⟨0, J⟩, by rw [st]; rfl⟩ fun l I => by rw [Y]; exact congrArg Option.isSome (h₁ I)
      cases (st B _ e).symm.trans L.2.1
      refine ⟨⟨0, n.trans K⟩, fun l => ?_⟩
      obtain ⟨k, hk⟩ : ∃ k, B.choice (muOf O P msg) ⟨0, n.trans K⟩ (0, I) r = some k := pick_all (fun _ => fit) hg R.pick.1 _ _
      rw [L.ready, hk, Option.bind_some]
      refine congrArg Option.isSome (if_pos ⟨admits, ?_⟩)
      have M := R.orders.1
      rw [rest_zero, show B.y ⟨0, n.trans K⟩ r l = 0 by simp only [Begun.y, Y, Z L, add_zero], ← Levers.Wit.real_zero]
      refine h₂ _ (le_min (k₅.trans (inv_le_one_of_one_le₀ M.le)) (k₅.trans_eq ?_))
      exact ((congrArg exp (Levers.Wit.zero_theta I _)).trans (by rw [exp_neg, exp_log (by linarith)])).symm)
    (fun B j x v r k L => by
      cases (st B _ x).symm.trans L.2.1
      have hw : B.w j (0, I) r k = G.ρ.moves I 0 k := by
        rw [Begun.w, pos L]; funext p; rw [candidate, Pi.add_apply]; simp
      have z c u : reached (.of a 0) c u = 0 := by simp only [reached, PK.of, Levers.Wit.high_zero, a, app_zero_mat, scale_zero, sub_zero]
      have hb : highBits 0 = 0 := funext fun p => show useHint false 0 = 0 by decide +kernel
      have lo : beta (B.lo j) = 0 := by
        rw [B.low_sum]; simp only [Y, Common.image_zero, Levers.Wit.index_zero, low_zero, sum_const_zero, Levers.Wit.beta_zero]
      simp only [hw, lo, Y, t, show P₀.a = a from rfl, show P₀.file = F from rfl, show P₀.t = 0 from rfl, Prod.fst_zero, scale_zero, add_zero, sum_const_zero]
      refine ⟨by simp [size], Option.ne_none_iff_exists'.2 ⟨_, given_eq.2 ⟨⟨short _, fun p => ?_, ?_⟩, rfl⟩⟩⟩
      · simp only [combine, z, hb, Pi.zero_apply]
        rcases mem_insert.1 ((moves k).1 p) with h | h
        · rw [h]; decide +kernel
        · rw [mem_singleton.1 h]; decide +kernel
      · simpa only [combine, z, hb, weight, Pi.zero_apply, decide_eq_true_eq, ne_comm] using (moves k).2) hf
  refine ⟨?_, fun msg' other => ?_⟩
  · obtain ⟨σ, u, p, c, cp, w, ap, w', z, g, rel⟩ := run (f' := pure) (g := id) fun σ _ => .pure σ
    simp only [bind_pure] at c
    let E : View G Forgery → Bytes → Prop := fun _ input => (Key.of 0 0 : Key G).Passes (fun _ _ => some y) ∧ weight σ.2.h ≤ 55 ∧ σ.1 = msg ∧
      (msg ∈ u.approved ∧ ∀ m ∈ u.approved, m = msg) ∧ Released u.flags input ∧ (∀ i ∈ S.honest, (u.books i).res = 1 ∧ (u.books i).att = (3 + 1) * G.ρ.K) ∧ p.copies = 0
    have h := is_verified (v := ⟨a, Key.of 0 0, fun _ _ => some y, σ, u⟩) w.key g E
    obtain ⟨b, hb⟩ := can_exists O.strict_total (Verified D E ⟨a, Key.of 0 0, fun _ _ => some y, σ, u⟩)
    obtain rfl : b = True := (h.2.2.eq _ (loosen rfl hb)).trans
      (eq_true ⟨pass, h.1, h.2.1, ⟨ap, w.approved⟩, rel, fun i hi => by simpa only [if_pos (show i ∈ P₀.S.honest from hi)] using w.books i, cp⟩)
    exact pr_pos f (can_bind.2 ⟨a, can_sample.2 (by simp), can_bind.2 ⟨_, can_sample.2 mk, can_bind.2 ⟨_, can_sample.2 mc, can_bind.2 ⟨(σ, u, p), c, hb⟩⟩⟩⟩)
  · obtain ⟨σ, u, p, c, -, w, -⟩ := run (f' := fun σ => if σ = nothing then pure nothing else blank D a msg') (g := fun _ => O.blank a msg')
      fun σ ne => by rw [if_neg ne]; exact reads_blank a msg'
    replace c : Can O.strict ((relayed D i₀ (later D gid F S msg msg') (a, (Key.of 0 0 : Key G).shown, fun _ _ => some y)).serve (party pr D a (Key.of 0 0))
        Earned.AnySet.start) (O.blank a msg', u, p) := by
      unfold relayed later
      unfold relayed at c
      exact c
    refine pr_pos f (can_bind.2 ⟨a, can_sample.2 (by simp), can_bind.2 ⟨_, can_sample.2 mk, can_bind.2 ⟨_, can_sample.2 mc, can_bind.2 ⟨(_, u, p), c, ?_⟩⟩⟩⟩)
    dsimp only
    rw [w.key, Option.elim]
    obtain ⟨b, hb⟩ := can_exists O.strict_total (forged (Any.Code.hash D) (.of a 0) (O.blank a msg')
      fun _ input => if Win.approval = .approval then (O.blank a msg').1 ∉ u.approved else ¬ Released u.flags input)
    exact can_map.2 ⟨b, hb, (eq_true ⟨pass, (can_blank (loosen rfl hb)).2 (by rw [if_pos rfl]; exact fun k => other (w.approved _ k))⟩).symm⟩
end RimeCapped.Levers.Any.Wit.Earns
