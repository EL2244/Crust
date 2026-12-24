import Nunatak.Engine.Proof.Links.Body
/-! # Runs that keep their parts

The map of parts of the hop to stored answers leaves the parts of runs under two honest signers as they are. So such a run takes
its part and its bodies alike on a state and on the state with the parts of the other runs changed. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

/-- The part of a run under roles with a corrupt signer keeps only what the honest signer still reads. -/
def strip (c : Corruption) : PartMap F M := fun plan _ P => if BothHonest c plan.roles then P else reduce P
theorem mapRun_both {c : Corruption} {r : Run F M} (h : BothHonest c r.plan.roles) : mapRun (strip c) r = r := by
  have : strip (F := F) (M := M) c r.plan r.me = id := funext fun P => if_pos h
  simp only [mapRun, this, Option.map_id, id]
/-- The map leaves the runs under the name `sd` as they are. -/
def Still (φ : PartMap F M) (sd : Sid) (z : RState F M) : Prop := ∀ r ∈ z.runs, r.sid = some sd → mapRun φ r = r

theorem ite_same {α : Sort _} {b c : Prop} {i : Decidable b} {j : Decidable c} {x y u v : α} (h : b ↔ c) (h1 : x = u)
    (h2 : y = v) : @ite α b i x y = @ite α c j u v := by
  subst h1 h2
  by_cases e : b
  · rw [if_pos e, if_pos (h.1 e)]
  · rw [if_neg e, if_neg (mt h.2 e)]

section Still
variable {φ : PartMap F M} {sd : Sid} {z z' : RState F M} {c : Corruption}
theorem Tidy.still (h : Tidy c z) {rq : Request} (hn : (rq, sd) ∈ z.names) (hb : BothHonest c rq.plan.roles) :
    Still (strip c) sd z := fun r hr e => by
  obtain ⟨rq', e1, e2⟩ := h.named r hr sd e
  obtain rfl : rq' = rq := h.one _ e2 _ hn rfl
  exact mapRun_both (plan_of_request e1 ▸ hb)
theorem Still.set (h : Still φ sd z) {i : ℕ} {r : Run F M} (hr : mapRun φ r = r) (e : z'.runs = z.runs.set i r) :
    Still φ sd z' := fun x hx e' => by
  rcases List.mem_or_eq_of_mem_set (e ▸ hx) with hx | rfl
  exacts [h x hx e', hr]
theorem Still.find (h : Still φ sd z) (p : Run F M → Bool) (hp : ∀ r, p (mapRun φ r) = p r) (hs : ∀ r, p r → r.sid = some sd) :
    (mapParts φ z).runs.find? p = z.runs.find? p := by
  rw [mapParts_find φ z p hp]
  cases e : z.runs.find? p with
  | none => rfl
  | some r => exact congrArg some (h r (List.mem_of_find?_eq_some e) (hs r (List.find?_some e)))
theorem Still.otherPart (h : Still φ sd z) (r : Run F M) (P : Part F M) : (mapParts φ z).otherPart r sd P = z.otherPart r sd P := by
  unfold RState.otherPart
  rw [h.find _ (fun _ => rfl) fun _ e => (of_decide_eq_true e).2]
theorem Still.falseDealerAt (h : Still φ sd z) (A : Mat) (seed : Piece → Sid → Seed F M) (rq : Request) (r : Run F M)
    (P : Part F M) : falseDealerAt c A (mapParts φ z) seed rq sd r P = falseDealerAt c A z seed rq sd r P := by
  refine propext (and_congr Iff.rfl ⟨?_, fun ⟨r', h1, h2, h3, h4⟩ => ⟨r', ?_, h2, h3, h4⟩⟩)
  · rintro ⟨_, h1, h2, h3, h4⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 h1
    rw [h r' hr' h3] at h2 h3 h4
    exact ⟨r', hr', h2, h3, h4⟩
  · exact List.mem_map.2 ⟨r', h1, h r' h1 h3⟩
theorem ideal_mapParts (A : Mat) (piece : Party → ModPair) (seedP : Piece → Sid → Seed F M) {rq : Request}
    (h : c.At rq.plan.roles 0 → Still φ sd z) (st : Protocol.State M) :
    ideal c A piece seedP rq sd (mapParts φ z) st = ideal c A piece seedP rq sd z st := by
  by_cases h0 : c.At rq.plan.roles 0
  · have e (i : Signer) := (h h0).find (fun r => r.me = i ∧ r.sid = some sd ∧ r.party = rq.plan.roles (roleOf i))
      (fun _ => rfl) fun _ e => (of_decide_eq_true e).2.1
    simp only [ideal, e]
    rfl
  · simp only [ideal, if_neg h0]
    rfl
end Still

section Play
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (π : Play F M) {h h' : Hook F M W Q R σ} (A : Mat) (c : Corruption)
  {φ : PartMap F M}
/-- A result with the parts of its runs changed by `φ`. -/
def liftParts (φ : PartMap F M) {α : Type} (q : α × (RState F M × σ)) : α × (RState F M × σ) := (q.1, mapParts φ q.2.1, q.2.2)
theorem run_congr (ho : h'.ora = h.ora) {α : Type} (p : Ask F M α) (s : σ) : h'.run p s = h.run p s := by
  unfold Hook.run; rw [ho]
theorem partAfter_map (ho : h'.ora = h.ora) (seed : Piece → Sid → Seed F M) (i : ℕ) {r : Run F M}
    (hr : ∀ r' : Run F M, r'.plan = r.plan → mapRun φ r' = r') (rq : Request) (sd : Sid) (x : Part F M) (mac : B32)
    (z : RState F M) (s : σ) : π.partAfter h' A c seed i r rq sd x mac (mapParts φ z) s =
      liftParts φ <$> π.partAfter h A c seed i r rq sd x mac z s := by
  unfold Play.partAfter
  simp only [run_congr ho]
  rw [map_bind]
  refine bind_congr fun q => ?_
  rw [← mapParts_slip]
  generalize (if mac = q.1 then _ else none : Option (Part F M)) = o
  rcases o with _ | P
  · simp only [map_pure, liftParts]
    rw [mapParts_setRun, hr _ (by rfl)]; rfl
  · simp only [map_bind]
    refine bind_congr fun q' => ?_
    split_ifs
    · simp only [map_bind, map_pure, liftParts]
      refine bind_congr fun q'' => ?_
      rw [mapParts_setRun, hr _ (by rfl)]; rfl
    · simp only [map_pure, liftParts]
      rw [mapParts_setRun, hr _ (by rfl)]; rfl
theorem takeAfter_map (ho : h'.ora = h.ora) (seed seedS seedS' : Piece → Sid → Seed F M) (i : ℕ) {r : Run F M}
    (hr : ∀ r' : Run F M, r'.plan = r.plan → mapRun φ r' = r') (rq : Request) (sd : Sid) (P : Part F M) (b : Body F)
    {z : RState F M} (hz : Still φ sd z)
    (hS : ∀ y s, Still φ sd y → h'.settle seedS' rq sd (mapParts φ y) s = h.settle seedS rq sd y s) (s : σ) :
    π.takeAfter h' A c seed seedS' i r rq sd P b (mapParts φ z) s =
      liftParts φ <$> π.takeAfter h A c seed seedS i r rq sd P b z s := by
  unfold Play.takeAfter
  simp only [run_congr ho, hz.otherPart]
  rw [map_bind]
  refine bind_congr fun q => ?_
  obtain ⟨⟨out, st⟩, s₁⟩ := q
  dsimp only
  simp only [← mapParts_slip]
  simp only [hz.falseDealerAt]
  generalize hy : ((z.slip _ _).slip _ _).slip _ _ = y
  have hy' : Still φ sd y := fun x hx => hz x (by rw [← hy, slip_runs, slip_runs, slip_runs] at hx; exact hx)
  have e := mapParts_setRun φ y i { r with st := st, done := decide (st.delivered ∧ ¬ st.failed) }
  rw [hr _ (by rfl)] at e
  rw [← e]
  rcases out with _ | o
  · dsimp only
    split_ifs <;> rfl
  · dsimp only
    by_cases hd : st.delivered
    · rw [if_pos hd, if_pos hd]
      rw [show ∀ (y : RState F M) r' g, (mapParts φ y).keepWith r' sd g = mapParts φ (y.keepWith r' sd g) from fun _ _ _ => rfl,
        mapParts_ready]
      split_ifs
      · rw [hS _ _ (hy'.set (hr _ (by rfl)) rfl), map_bind]; rfl
      · rfl
    · rw [if_neg hd, if_neg hd]; rfl

/-- What the MAC on a padded part reads. -/
def macOf : Part F M → MacIn F M | .inl p => .one p | .inr p => .two p
/-- An honest dealer gave the padded part `x` with the MAC `mac`. -/
def Given (c : Corruption) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (dealt : List (Request × Sid × Answer F M)) : Prop :=
  ¬ c.At rq.plan.roles 0 → ∃ d ∈ dealt, d.1 = rq ∧ d.2.1 = sd ∧
    (match x with | .inl p => d.2.2.1 = (p, mac) | .inr p => d.2.2.2 = (p, mac))
variable (h) in
/-- The end of the taking of a part, from the plain part if the run takes one. -/
def partEnd (I : Inputs F M) (i : ℕ) (r : Run F M) (rq : Request) (o : Option (Part F M)) (z : RState F M) (s : σ) :
    Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) :=
  match o with
  | some P => h.run (π.digests I P) s >>= fun q =>
    if r.me = 0 then h.run (π.send I P { r.st with part := some P }) q.2 >>= fun q' =>
      pure (some (some (z.seen c rq I q'.1.1), false), (z.setRun i { r with st := q'.1.2, gs := some q.1 }, q'.2))
    else pure (some (none, false), (z.setRun i { r with st := { r.st with part := some P }, gs := some q.1 }, q.2))
  | none => pure (none, (z.setRun i { r with st := { r.st with failed := true } }, s))
theorem partAfter_eq (seed : Piece → Sid → Seed F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32)
    (z : RState F M) (s : σ) : π.partAfter h A c seed i r rq sd x mac z s =
    h.run (ask' (.mac (seed (pieceOf r.me) sd).linkMac (macOf (cutPart rq x)))) s >>= fun q : B32 × σ =>
      partEnd π h c (Run.inputs F M A r rq sd seed) i r rq
        (if mac = q.1 then π.plain (Run.inputs F M A r rq sd seed) (cutPart rq x) else none)
        (z.slip .part (mac = q.1 ∧ ¬ Given c rq sd (cutPart rq x) mac z.dealt)) q.2 := by
  unfold Play.partAfter
  rcases x with p | p
  all_goals
    refine bind_congr fun q => ?_
    dsimp only [cutPart]
    generalize (if mac = q.1 then _ else none : Option (Part F M)) = o
    cases o with
    | none => rfl
    | some P =>
      unfold partEnd
      dsimp only
      refine bind_congr fun q' => ?_
      refine ite_same ?_ rfl rfl
      exact Fin.val_eq_zero_iff
variable (X : Plug F M Q R σ)
/-- The end of the taking of a part on the stored values. -/
def stageEnd (I : Inputs F M) (cs : Coins F) (i : ℕ) (r : Run F M) (o : Option (Stored F M)) (ok : Prop) (z : RState F M) (s : σ) :
    Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) :=
  match o with
  | some S =>
    if ok then
      if r.me = 0 then X.nextBody I S cs { r.st with part := some (S.part r.me) } >>= fun out =>
        pure (some (some out, false), (z.setRun i
          { r with st := { r.st with part := some (S.part r.me), mine := r.st.mine ++ [out] }, gs := some S.gs }, s))
      else pure (some (none, false), (z.setRun i { r with st := { r.st with part := some (S.part r.me) }, gs := some S.gs }, s))
    else pure (none, (z.setRun i { r with st := { r.st with failed := true } }, s))
  | none => pure (none, (z.setRun i { r with st := { r.st with failed := true } }, s))
theorem stagePart_eq (base : Ops F M W Q R σ) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32)
    (z : RState F M) (s : σ) (G : Store F M) : stagePart X A base c i r rq sd x mac z s G =
    base.seeds rq sd (z, s) >>= fun q => X.run (ask' (.mac (q.1 (pieceOf r.me) sd).linkMac (macOf (cutPart rq x)))) >>=
      fun mac' : B32 => stageEnd X (Run.inputs F M A r rq sd q.1) ((q.1 (pieceOf (1 - r.me)) sd).coins r.me) i r (G sd)
        (mac = mac' ∧ Given c rq sd (cutPart rq x) mac q.2.1.dealt)
        (q.2.1.slip .part (mac = mac' ∧ ¬ Given c rq sd (cutPart rq x) mac q.2.1.dealt)) q.2.2 := by
  simp only [Plug.run, ask', via_call]
  unfold stagePart
  rcases x with p | p
  all_goals
    refine bind_congr fun q => bind_congr fun mac' => ?_
    cases G sd with
    | none => rfl
    | some S =>
      unfold stageEnd
      dsimp only
      exact ite_same Iff.rfl rfl rfl
/-- The end of the taking of a body by run `i` (which is `r`), from its answer `out`, its new record `r'` and the slips: the
nonces dropped or kept, and the joining of the batch to signing. -/
def closing (settle : RState F M → σ → Prog Q R (σ × List ℕ)) (i : ℕ) (r r' : Run F M) (rq : Request) (sd : Sid)
    (g : Fin cap → Vec 5 (ZMod 8)) (out : Option (Option (Body F) × Bool)) (z : RState F M) (s : σ) :
    Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) :=
  match out with
  | none => pure (none, (if r.st.mine = [] then z.setRun i r' else (z.setRun i r').drop r.party r.plan, s))
  | some o =>
    if r'.st.delivered then
      if ((z.setRun i r').keepWith r' sd g).ready c rq sd then settle ((z.setRun i r').keepWith r' sd g) s >>= fun q =>
        pure (some o, (((z.setRun i r').keepWith r' sd g).join rq sd q.2, q.1))
      else pure (some o, ((z.setRun i r').keepWith r' sd g, s))
    else pure (some o, (z.setRun i r', s))
theorem closing_map {settle settle' : RState F M → σ → Prog Q R (σ × List ℕ)} (hS : ∀ y s, settle' (mapParts φ y) s = settle y s)
    (i : ℕ) (r r' : Run F M) (rq : Request) (sd : Sid) (g : Fin cap → Vec 5 (ZMod 8)) (out : Option (Option (Body F) × Bool))
    (z : RState F M) (s : σ) : closing c settle' i (mapRun φ r) (mapRun φ r') rq sd g out (mapParts φ z) s =
      liftParts φ <$> closing c settle i r r' rq sd g out z s := by
  unfold closing
  rw [← mapParts_setRun]
  rcases out with _ | o
  · dsimp only
    by_cases e : r.st.mine = []
    · rw [if_pos e, if_pos (show (mapRun φ r).st.mine = [] from e)]; rfl
    · rw [if_neg e, if_neg (show ¬ (mapRun φ r).st.mine = [] from e)]; rfl
  · dsimp only
    by_cases hd : r'.st.delivered
    · rw [if_pos hd, if_pos (show (mapRun φ r').st.delivered from hd),
        show (mapParts φ (z.setRun i r')).keepWith (mapRun φ r') sd g = mapParts φ ((z.setRun i r').keepWith r' sd g) from rfl,
        mapParts_ready]
      split_ifs
      · rw [hS, map_bind]; rfl
      · rfl
    · rw [if_neg hd, if_neg (show ¬ (mapRun φ r').st.delivered from hd)]; rfl
theorem takeAfter_real (seed : Piece → Sid → Seed F M) (i : ℕ) (r : Run F M) {rq : Request} (sd : Sid) (P : Part F M)
    (b : Body F) (z : RState F M) (s : σ) (hc : c.At rq.plan.roles (roleOf (1 - r.me))) :
    Play.real.takeAfter h A c seed seed i r rq sd P b z s =
    h.run (Play.real.take (Run.inputs F M A r rq sd seed) (r.otherInputs A rq sd seed) P (z.otherPart r sd P) r.st b) s >>=
      fun q => closing c (h.settle seed rq sd) i r { r with st := q.1.2, done := decide (q.1.2.delivered ∧ ¬ q.1.2.failed) } rq sd
        ((Run.inputs F M A r rq sd seed).gFresh q.1.2) q.1.1
        ((z.slip .coin (q.1.1.isSome ∧ ¬ ∀ x ∈ b.coin, x.1 = shown ((seed (pieceOf (1 - r.me)) sd).coins r.me)
          ⟨(Inputs.coinsIn r.st).length % 5, Nat.mod_lt _ (by norm_num)⟩)).slip .signerRel (q.1.2.delivered ∧
          FalseRel (tabOwn A rq sd seed (1 - r.me)) ((Run.inputs F M A r rq sd seed).secondTables q.1.2 (1 - r.me)))) q.2 := by
  have h0 : ¬ c.At rq.plan.roles 0 := fun h => absurd (At.unique h hc) (Fin.succ_ne_zero _).symm
  unfold Play.takeAfter
  refine bind_congr fun q => ?_
  obtain ⟨⟨out, st⟩, s₁⟩ := q
  have e1 : ∀ (y : RState F M) (p : Prop) r', y.slip .dealerRel (p ∧ falseDealerAt c A z seed rq sd r' P) = y :=
    fun y p r' => if_neg fun h => h0 h.2.1
  have e2 : falseSignerAt c A seed rq sd { r with st := st } =
      FalseRel (tabOwn A rq sd seed (1 - r.me)) ((Run.inputs F M A r rq sd seed).secondTables st (1 - r.me)) :=
    propext (and_iff_right hc)
  have e3 : ∀ y : RState F M, y.seen c rq (Run.inputs F M A r rq sd seed) = id := fun y => funext fun _ => if_pos hc
  dsimp only
  simp only [e1, e2, e3, Option.map_id, id]
  rcases out with _ | o <;> rfl
theorem stageClose_closing (i : ℕ) (r : Run F M) (b : Body F) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M)
    (S : Stored F M) (out : Option (Option (Body F) × Bool)) (st : RunState F M) (z : RState F M) (s : σ) :
    stageClose X A c i r b rq sd seed S out st z s =
      closing c (X.settle rq sd) i r { r with st := st, done := decide (st.delivered ∧ ¬ st.failed) } rq sd
        ((Run.inputs F M A r rq sd seed).gFresh st) out
        ((z.slip .coin (out.isSome ∧ ¬ ∀ x ∈ b.coin, x.1 = shown ((seed (pieceOf (1 - r.me)) sd).coins r.me)
          ⟨(Inputs.coinsIn r.st).length % 5, Nat.mod_lt _ (by norm_num)⟩)).slip .signerRel (st.delivered ∧
          FalseRel (ownTabs A rq sd seed S.dealt (1 - r.me)) ((Run.inputs F M A r rq sd seed).secondTables st (1 - r.me)))) s := by
  rcases out with _ | o <;> rfl
end Play
end Nunatak.Engine.Links
