import Nunatak.Engine.Witness.WireRuns.Errand
import Nunatak.Engine.Witness.Reaches
/-! # Batches and signatures over the link as bytes

The proofs of the claims of `Statement.Carried`, and one instance of them: the layout of `Statement.Layout` under SHAKE256
(`AtLayout`). -/
noncomputable section
namespace Nunatak.Engine.Wire.Carried
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery
open Nunatak.Engine.Reaches (Path path_bind path_map path_via path_aside allKeys mark mark_inj aside_map exists_prf)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {L : ℕ} {α : Type}

section Play
variable [EarlyRule] {W : World} {C : Code F M L} {Fw : PairKey → Sid → Record F M L} {key : Party → PairKey} {c : Corruption}
  {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}
theorem leaves_play {P} {N : ByteNet W F M α} {z : RState F M} {st : RandState F M}
    (h : ∀ o H, ∃ P', On o P' (N.serve (realHost W C H (fun p nm => (Fw (key p) nm).2) ⟨c, a, s, piece, seeds Fw, key⟩)
      ((z.keyless, st.proto), False)) ∧ ∀ r, P' (r.1, (r.2.1.1.keyless, r.2.1.2.proto), r.2.2) → P r) :
    Leaves P (play W c C Fw key a s piece N z st) :=
  leaves_aside _ fun o => on_aside o _ fun H => by
    obtain ⟨P', this, imp⟩ := h o H
    rw [← serve_fixed W C a s piece H _ (sv := fun p sd => (Fw (key p) sd).1) (fun _ _ => (ite_self _).symm), on_map] at this
    simpa only [host_via, via_call, via_pure, fill] using on_mono o this imp
end Play
theorem delivers : Delivers := by
  intro _ W F M L C Fw key c a s piece plan z st hh ok stock
  refine leaves_play fun o H => ⟨_, on_schedule C H _ o (G := ⟨c, a, s, piece, seeds Fw, key⟩) (z := z.keyless)
    (leaving_dealing o _ _ _ _ _ _) hh (Ctx.takes_of_stock (G := ⟨c, a, s, piece, seeds Fw, key⟩) ok stock)
    (on_dealing ⟨c, a, s, piece, seeds Fw, key⟩ o hh ok stock)
    (Φ := fun rq sd u => Delivered a.2 piece (seeds Fw) key rq sd z.keyless st.proto u.1 u.2) False, ?_⟩
  exact fun r ⟨rq, sd, ok, e₁, e₂, _, h⟩ => ⟨rq, sd, ok, e₁, e₂, h⟩
theorem changedRefused : ChangedRefused := by
  intro _ W F M L C Fw key c a s piece plan z st d hh ok stock hd
  refine leaves_play fun o H => ⟨_, on_shifted C H _ o (G := ⟨c, a, s, piece, seeds Fw, key⟩) (z := z.keyless)
    (leaving_dealing o _ _ _ _ _ _) hh (Ctx.takes_of_stock (G := ⟨c, a, s, piece, seeds Fw, key⟩) ok stock)
    (on_dealing ⟨c, a, s, piece, seeds Fw, key⟩ o hh ok stock)
    (Φ := fun rq sd u => Delivered a.2 piece (seeds Fw) key rq sd z.keyless st.proto u.1 u.2) hd False, ?_⟩
  exact fun r ⟨rq, sd, ok, e₁, _, _, h⟩ => ⟨rq, sd, ok, e₁, h⟩
theorem changedLaterRefused : ChangedLaterRefused := by
  intro _ W F M L C Fw key c a s piece plan z st d k hh ok stock hd hk
  refine leaves_play fun o H => ⟨_, on_later C H _ o (G := ⟨c, a, s, piece, seeds Fw, key⟩) (z := z.keyless)
    (leaving_dealing o _ _ _ _ _ _) hh (Ctx.takes_of_stock (G := ⟨c, a, s, piece, seeds Fw, key⟩) ok stock)
    (on_dealing ⟨c, a, s, piece, seeds Fw, key⟩ o hh ok stock)
    (Φ := fun rq sd u => Delivered a.2 piece (seeds Fw) key rq sd z.keyless st.proto u.1 u.2)
    (by unfold bodyCount; split <;> omega) ?_ hd hk False, fun r ⟨rq, sd, ok, e₁, _, _, h⟩ => ⟨rq, sd, ok, e₁, h⟩⟩
  rintro rq sd u rfl h
  obtain ⟨r₀, r₁, e, -, -, -, e₁, e₂, e₃, e₄⟩ := h.runs
  refine ⟨r₀, r₁, e, ?_⟩
  rw [e₁, e₂, e₃, e₄, bodyCount, bodyCount]
  split <;> rfl
theorem besideDelivers : BesideDelivers := by
  intro _ W F M L C Fw key a s piece me n plan z st run
  refine leaves_play fun o H => ⟨_, on_mirror C H (fun p nm => (Fw (key p) nm).2) o
    (G := ⟨⟨plan.roles (roleOf me), true⟩, a, s, piece, seeds Fw, key⟩) (z := z.keyless) rfl run n False, ?_⟩
  rintro r ⟨ok, rq, sd, x, e₁, rfl, -, h⟩
  refine ⟨ok, _, e₁, rfl, rfl, fun u => ?_⟩
  obtain ⟨⟨e, d, -, x₁, x₂⟩, last⟩ := h u
  exact ⟨e, d, (show r.2.1.2.proto = _ from d.records) ▸ holds_true o (z' := r.2.1.1) run.1 x₁ x₂ last⟩
theorem signsOverBytes : SignsOverBytes := by
  intro E H expandA F M L C Fw key keys c a s piece named roles n msg h1 h2 h3 hk W
  exact leaves_play fun o Hh => ⟨_, on_errand C Hh (fun p nm => (Fw (key p) nm).2) o (G := ⟨c, a, s, piece, seeds Fw, key⟩)
    h1 h2 h3 (fun p q => congrArg Fw (hk p q).2) (fun p q => (hk p q).1) n False, fun _ h => h⟩
theorem premiseHolds : PremiseHolds := by
  intro E H expandA F M L C key a s piece roles msg hE hk h1 h2 h3 hw W
  obtain ⟨X, P, σ, pass, whole⟩ := Reaches.passes (roles := roles) hE 0 0 (fun _ => Nunatak.Witness.piece0) h1 h2 h3 hw
  obtain ⟨f, hf⟩ := exists_prf (F := F) (M := M) hk roles X P
  obtain ⟨_, _, p⟩ := passing expandA h1 h2 h3 pass whole
  refine ⟨fun k sd => (f k sd, 0), 0, σ, ?_⟩
  refine (fun all => ⟨all, p.accepted, fun c n => leaves_mono (signsOverBytes H expandA F M L C _ key key c a s piece piece
    roles n msg h1 h2 h3 fun _ _ => ⟨rfl, rfl⟩) fun r ⟨_, sd, _, h⟩ => (h 0 σ (all sd).1 (all sd).2).1⟩) fun sd => ?_
  exact ⟨(hf sd).1 ▸ (hf sd).2.1 ▸ pass, (hf sd).1 ▸ (hf sd).2.1 ▸ whole⟩
theorem neverSigns : NeverSigns := by
  intro _ expandA F M L C Fw key keys p a s piece named roles n msg W
  have ok : (⟨roles, 1, [], [0]⟩ : Plan).Ok := by simp [Plan.Ok, Plan.nonces]
  have hh (r) : ¬ (⟨p, false⟩ : Corruption).At roles r := (not_at ..).1
  refine leaves_play fun o Hh => ⟨fun r => r.1 = none, ?_, fun _ h => h⟩
  rw [errand, dif_neg fun ⟨_, h⟩ => hh _ h, serve_seq, show dealing (W := W) ⟨p, false⟩ a.2 named (seeds Fw) keys roles =
    dealing ⟨p, false⟩ a.2 piece (seeds Fw) key roles from (if_neg (hh 0)).trans (if_neg (hh 0)).symm]
  refine on_seq o (on_schedule C Hh _ o (G := ⟨⟨p, false⟩, a, s, piece, seeds Fw, key⟩) (z := RState.init F M)
    (leaving_dealing o _ _ _ _ _ _) (fun _ => hh _) (fun _ => ⟨ok, by simp⟩)
    (on_dealing ⟨⟨p, false⟩, a, s, piece, seeds Fw, key⟩ o (plan := ⟨roles, 1, [], [0]⟩) (fun _ => hh _) ok (by simp))
    (Φ := fun rq sd u => Delivered a.2 piece (seeds Fw) key rq sd (RState.init F M) ⟨[], [], [], []⟩ u.1 u.2) False) ?_
  rintro ⟨_, ⟨z, _⟩, f⟩ ⟨⟨plan, n₁, n₂⟩, sd, _, rfl, rfl, -, h⟩
  obtain rfl := (h (unused_init sd)).2.1.records
  rw [serve_pass C (signing_deliver ..).aloof, on_map, serve_deliver, on_map]
  refine on_mono o (Reaches.on_left (Reaches.Track.deliver (X := fun K => (seedOf F M (seeds Fw) key roles K sd).nonce 0)
    (P := fun K => (seedOf F M (seeds Fw) key roles K sd).attempt 0) p piece
    ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun _ e => (Option.some_ne_none _ e.symm).elim,
      fun _ e => (Option.some_ne_none _ e.symm).elim, fun _ e => (Option.some_ne_none _ e.symm).elim⟩ 0 0 0)) fun r h => ?_
  exact Option.not_isSome_iff_eq_none.1 fun e => let ⟨mu, w, x⟩ := (h e).2; Protocol.Witness.never_whole mu w x
theorem runsAreGames : RunsAreGames := by
  intro _ W F M L C c Fw strong B
  constructor
  · simp only [game, gameBody, Wire.play, realRun, run, aside_map, map_bind, map_pure, End.won, Bad]
  · simp only [openProg, Wire.play, randomRun, run, aside_map, map_bind, map_pure, End.won, Bad]
    rfl
/-- A program of the world alone leaves both tables of private oracles as they were. -/
theorem keeps_world {Z Z' Y : Type} {V : Z → Type} {V' : Z' → Type} {U : Y → Type} (ν' : (z : Z') → PMF (V' z))
    (ν'' : (y : Y) → PMF (U y)) (p : Prog Z V α) (T T') :
    ((p.via fun z => call (R := Two (Two V V') U) (.inl (.inl z))).serve (keeps ν'') T').serve (keeps ν') T =
      (fun a => ((a, T'), T)) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- The host of the byte game under the drawn keys `k` and the named keys is the host of `play` under the merged keys. -/
theorem host_is_play [EarlyRule] (W : World) (c : Corruption) (C : Code F M L) (Fw : PairKey → Sid → Record F M L)
    (k keys : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) {Q : Type} {R : Q → Type} (lift hash) :
    host (Q := Q) (R := R) C (hook W c Fw lift (fun p sd => pure (Fw (k p) sd).1) a s piece keys) hash
        (fun p name i j => if hiddenKey c p then pure ((Fw (k p) name).2 i j) else pure ((Fw (keys p) name).2 i j)) a.2 c piece =
      host C (hook W c Fw lift (fun p sd => pure (Fw (if hiddenKey c p then k p else keys p) sd).1) a s piece
        fun p => if hiddenKey c p then k p else keys p) hash
        (fun p name i j => pure ((Fw (if hiddenKey c p then k p else keys p) name).2 i j)) a.2 c piece := by
  congr 1
  · unfold hook
    congr 1
    funext p rq sd st
    by_cases h : hiddenKey c p <;> simp only [h, if_true, if_false]
  · funext p name i j
    by_cases h : hiddenKey c p <;> simp only [h, if_true, if_false]
theorem runsArePlays : RunsArePlays := by
  intro _ W F M L C c Fw B
  simp only [realRun, run, play, aside, host_is_play, serve_seq, serve_map, serve_sample, serve_pure, keeps_world, map_bind,
    bind_map_left, Functor.map_map, map_pure, bind_assoc, pure_bind]

section Reaches
variable [E : EarlyRule] {H : Bytes → Out} {expandA : Rho → Mat} {msg : Bytes} (C : Code F M L) {c : Corruption}
  {named : Party → ModPair} {keys : Party → PairKey} {roles : Roles} (n : B32) {Fw : PairKey → Sid → Record F M L}
/-- A path of a run under fixed answers, which give the name 0 and the records `v` under the hidden keys. -/
theorem path_run {Q : Type} {R : Q → Type} {ω : (x : Q) → R x} {lift hash seed pad} {o : (y : Call F M) → Call.Reply F M y}
    {Hh : (y : Hash) → y.Reply} {g : (y : (World.plain H expandA).Q) → (World.plain H expandA).R y} {v : Party → Sid → Record F M L}
    (K : (x : Q) → HostProg (F := F) (M := M) (.plain H expandA) (R x))
    (hK : ∀ x P, Path (Reaches.both g o) P (K x) ↔ P (ω x)) (e₁ : ∀ y, (lift y).via K = call y)
    (e₂ : ∀ y, (hash y).via K = pure (Hh y)) (e₃ : ∀ p sd, (seed p sd).via K = pure (v p sd).1)
    (e₄ : ∀ p nm i j, (pad p nm i j).via K = pure ((v p nm).2 i j)) (ho : ∀ rq, o (.sid rq) = (0 : Sid))
    (hv : Spread c Fw keys (fun p sd => (v p sd).1) 0) {rho s} (hs : s ∈ Stock.key.support) {J σ} {full : Party → Seed F M}
    (hf : ∀ p, full p = if hiddenKey c p then (v p 0).1 else seeds Fw (keys p) 0)
    (pass : PassesBoth E H (rho, expandA rho) s (update named c.party ((modq s.1, modq s.2) - ∑ p ∈ Finset.univ.erase c.party, named p))
      roles J (fun K => (full (roles (lacking K))).nonce 0) (fun K => (full (roles (lacking K))).attempt 0) msg σ)
    (whole : Whole (cOf H (fixedMu H (.of (rho, expandA rho) (image (expandA rho) s)) msg) (highBitsOf (expandA rho)
      (fun K => (full (roles (lacking K))).nonce 0) fun K => (full (roles (lacking K))).attempt 0))) :
    Path ω End.signed (run (.plain H expandA) c C Fw (courier (.plain H expandA) c C Fw named keys roles n msg) lift hash seed pad) := by
  obtain ⟨h1, h2⟩ := Stock.key_short hs
  have inj : Injective fun q => mark q 0 := fun _ _ e => (mark_inj e).1
  let G : Ctx F M := ⟨c, (rho, expandA rho), s, update named c.party ((modq s.1, modq s.2) - ∑ p ∈ Finset.univ.erase c.party, named p),
    fun k sd => if hiddenKey c (invFun (fun q => mark q 0) k) then (v (invFun (fun q => mark q 0) k) sd).1
      else seeds Fw (keys (invFun (fun q => mark q 0) k)) sd, fun q => mark q 0⟩
  have e (p sd) : G.Fpr (G.key p) sd = if hiddenKey c p then (v p sd).1 else seeds Fw (keys p) sd := by
    simp only [G, leftInverse_invFun inj p]
  have e' (K) : seedOf F M G.Fpr G.key roles K 0 = full (roles (lacking K)) := (e ..).trans (hf _).symm
  have := path_errand C Hh (fun p nm => if hiddenKey c p then (v p nm).2 else (Fw (keys p) nm).2) o (G := G) h1 h2
    (Reaches.sum_pieces ..) (Fw := Fw) (named := named) (keys := keys) (expandA := expandA)
    (fun p q => funext fun sd => by rw [e, if_neg q, if_neg q]; rfl)
    (fun p q => (update_of_ne (fun x => q fun _ => x) ..).symm) n False e (sd := 0) ho hv (fun _ _ => rfl)
    (roles := roles) (msg := msg) (J := J) (σ := σ) (by simp only [e']; exact pass) (by simp only [e']; exact whole) g
  refine ⟨rho, by simp, s, hs, (path_bind (p := ((courier _ c C Fw named keys roles n msg).rest (G.a, image G.a.2 s)).serve _ _) _).2
    ((path_via hK).1 ?_)⟩
  erw [host_via C c Fw (rho, expandA rho)]
  simp only [via_ite, via_pure, e₁, e₂, e₃, e₄, ← apply_ite pure, courier]
  rw [serve_map, path_map]
  simp only [fixedHost, fixedHook, ite_apply] at this
  refine this.mono fun r ⟨a₁, a₂, a₃, a₄, a₅⟩ => ?_
  simp only [a₁, Option.getD_some]
  erw [a₂]
  exact ⟨trivial, a₃, a₄, a₅⟩
end Reaches
theorem fresh_key (l : List B32) (h : l.length < 2 ^ 256) : ∃ k, k ∉ l := by
  by_contra! q
  have := (Finset.card_le_card fun k _ => List.mem_toFinset.2 (q k) : Finset.univ.card ≤ _).trans l.toFinset_card_le
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  omega
theorem reaches : Reaches := by
  rintro H expandA msg ⟨rho, s, hs, hw⟩ E F M L C c named keys roles n hE W
  obtain ⟨h1, h2⟩ := Stock.key_short hs
  have h3 := Reaches.sum_pieces named c.party (modq s.1, modq s.2)
  let o : (y : Call F M) → Call.Reply F M y := fun y => match y with
    | .sid _ => 0
    | y => (ν F M y).support_nonempty.choose
  have ho (y) : o y ∈ (ν F M y).support := by cases y <;> simp [ν]
  let Hh : (y : Hash) → y.Reply := fun y => (Hash.ν y).support_nonempty.choose
  have hH (y) : Hh y ∈ (Hash.ν y).support := (Hash.ν y).support_nonempty.choose_spec
  obtain ⟨X, P, σ, pass, whole⟩ := Reaches.passes (roles := roles) hE 0 0 (fun _ => Nunatak.Witness.piece0) h1 h2 h3 hw
  have random (Fw : PairKey → Sid → Record F M L) (v : Party → Sid → Record F M L) (hv : Spread c Fw keys (fun p sd => (v p sd).1) 0)
      {J σ full} (hf pass whole) : 0 < W.Pr (End.signed <$> randomRun W c C Fw (courier W c C Fw named keys roles n msg)) :=
    Path.pos (o := fun _ => ()) (path_aside (o := fun y => v y.1 y.2) (fun _ => PMF.mem_support_uniformOfFintype _)
      (path_aside ho (path_aside hH (path_run C n (v := v) (Hh := Hh) (o := o) (g := fun _ => ()) (rho := rho) (J := J) (σ := σ) (full := full)
        (fun | .inl (.inl (.inl y)) => y.elim | .inl (.inl (.inr y)) => pure (v y.1 y.2)
             | .inl (.inr y) => call (R := Two W.R (Call.Reply F M)) (.inr y) | .inr y => pure (Hh y))
        (by rintro (((⟨⟨⟩⟩ | _) | _) | _) _ <;> rfl) (by rintro (⟨⟨⟩⟩ | _); rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ => rfl) hv hs hf pass whole))))
  refine ⟨fun hk => ?_, fun Fw => ?_⟩
  · obtain ⟨f, hf⟩ := exists_prf (F := F) (M := M) hk roles X P
    refine ⟨fun k sd => (f k sd, 0), Path.pos (o := fun _ => ()) (path_aside ho (path_aside hH ⟨keys, by simp,
      path_run C n (v := fun p sd => (f (keys p) sd, 0)) (Hh := Hh) (o := o) (g := fun _ => ()) (full := fun p => f (keys p) 0) (fill Hh)
        (by rintro (_ | _) _ <;> rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
        ⟨fun p _ => (hf 0).2.2.1 p, fun p p' _ _ => (hf 0).2.2.2 p p', fun p q k a p' q' => (hf 0).2.2.2 p p' (fun e => q (e ▸ q')) k a⟩
        hs (fun _ => (ite_self _).symm) ((hf 0).1 ▸ (hf 0).2.1 ▸ pass) ((hf 0).1 ▸ (hf 0).2.1 ▸ whole)⟩))⟩
  by_cases act : c.active
  swap
  · obtain ⟨f, hf⟩ := exists_prf (F := F) (M := M) (fun _ _ e => (mark_inj e).1 : Injective fun q => mark q 0) roles X P
    exact random Fw (fun p sd => (f (mark p 0) sd, 0)) ⟨fun p _ => (hf 0).2.2.1 p, fun p p' _ _ => (hf 0).2.2.2 p p',
      fun p q => absurd (fun a => absurd a act) q⟩ (full := fun p => f (mark p 0) 0) (fun p => (if_pos fun a => absurd a act).symm)
      ((hf 0).1 ▸ (hf 0).2.1 ▸ pass) ((hf 0).1 ▸ (hf 0).2.1 ▸ whole)
  let l := [0, 1, 2].flatMap fun p : Party => allKeys (seeds Fw (keys p) 0)
  obtain ⟨k₁, n₁⟩ := fresh_key l (by simp [l, allKeys])
  obtain ⟨k₂, n₂⟩ := fresh_key (k₁ :: l) (by simp [l, allKeys])
  obtain ⟨k₃, n₃⟩ := fresh_key (k₂ :: k₁ :: l) (by simp [l, allKeys])
  obtain ⟨x, y, σ, p₁, p₂, w⟩ := canSign H (rho, expandA rho) s _ roles (pieceLackedBy roles c.party)
    (fun K => (seeds Fw (keys (roles (lacking K))) 0).nonce 0) (fun K => (seeds Fw (keys (roles (lacking K))) 0).attempt 0) msg h1 h2 h3 hw
  let v : Seed F M := { Classical.arbitrary (Seed F M) with
    nonce := fun _ => x, attempt := fun _ => y, linkMac := k₁, salt := k₂, exchangeMac := k₃ }
  have at' {β : Type} (g : Seed F M → β) : (fun K => g (if hiddenKey c (roles (lacking K)) then v else seeds Fw (keys (roles (lacking K))) 0)) =
      update (fun K => g (seeds Fw (keys (roles (lacking K))) 0)) (pieceLackedBy roles c.party) (g v) := funext fun K => by
    by_cases q : K = pieceLackedBy roles c.party
    · rw [q, update_self, if_pos (show hiddenKey c _ from fun _ => by simp [pieceLackedBy])]
    · rw [update_of_ne q, if_neg fun e : hiddenKey c _ => q (by simp [pieceLackedBy, ← e act])]
  simp only [List.mem_cons, not_or] at n₂ n₃
  refine random Fw (fun _ _ => (v, 0)) ⟨fun _ _ => by simp [allKeys, v, Ne.symm n₂.1, Ne.symm n₃.1, Ne.symm n₃.2.1],
    fun p p' a b e => absurd ((a act).trans (b act).symm) e, fun p _ k a _ _ b => ?_⟩ (J := pieceLackedBy roles c.party) (σ := σ)
    (fun _ => rfl) (by rw [at' (·.nonce 0), at' (·.attempt 0)]; exact hE.elim (· ▸ p₁) (· ▸ p₂))
    (by rw [at' (·.nonce 0), at' (·.attempt 0)]; exact w)
  have : k ∈ l := List.mem_flatMap.2 ⟨p, by fin_cases p <;> simp, a⟩
  simp only [allKeys, v, List.mem_cons, List.not_mem_nil, or_false] at b
  rcases b with rfl | rfl | rfl
  exacts [n₁ this, n₂.2 this, n₃.2.2 this]

/-- **A signature at the design's layout, under SHAKE256.** Take a field with `2^256` elements, the layout of Algorithm 7 with
pads of 350,053 bytes, the empty context and message, and any function in place of ExpandA. Under each corruption and each
named rule at step 3, the courier gets a signature with positive chance, as in `ReachesAt`. The proof meets it at the zero key. -/
def AtLayout : Prop := ∃ (F : Field₂) (co : F.E ≃ B32), Fintype.card F.E = 2 ^ 256 ∧ ∀ M : EtaMac,
  ∃ C : Code F M Layout.padBytes, Layout.Is co C ∧ ∀ [E : EarlyRule] (expandA : Rho → Mat) (c : Corruption)
    (named : Party → ModPair) (keys : Party → PairKey) (roles : Roles) (n : B32), E.Named →
    let W : World := .plain Fips204.real.out expandA
    (Injective keys → ∃ Fw, 0 < W.Pr (End.signed <$> realRun W c C Fw (courier W c C Fw named keys roles n [0, 0]))) ∧
      ∀ Fw, 0 < W.Pr (End.signed <$> randomRun W c C Fw (courier W c C Fw named keys roles n [0, 0]))
theorem atLayout : AtLayout := by
  obtain ⟨F, hF⟩ := Layout.atDesign.1
  obtain ⟨co⟩ := Layout.atDesign.2 F hF
  exact ⟨F, co, hF, fun M => ⟨Layout.code co M, ⟨rfl, rfl, rfl⟩, fun expandA c named keys roles n hE =>
    reaches _ expandA _ (Reaches.hashesMeet expandA).1 F M _ _ c named keys roles n hE⟩⟩
/-- A well-formed plan may name one old nonce at two places, which the design refuses. -/
theorem plan_twice (roles : Roles) (x : Sid × Fin cap) : (⟨roles, 0, [x, x], [0, 1]⟩ : Plan).Ok := by
  simp [Plan.Ok, Plan.nonces]
  exact ⟨by decide, fun j hj => by omega⟩
/-- A run that signed is not won. -/
theorem signed_not_won {e : End} (h : e.signed) (strong : Bool) : ¬ e.won strong := by
  rintro (⟨-, w⟩ | w | w)
  · cases strong
    exacts [w (List.mem_map.2 ⟨_, h.2.1, rfl⟩), w h.2.1]
  exacts [w h.2.2.1, h.2.2.2 w]
end Nunatak.Engine.Wire.Carried
