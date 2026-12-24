import Refine.MoulinMajorityFull.Proof.ClaimKeepsOra
import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunBase
import MoulinMajority.Proof.Approvals.GateBase
open Common.Hop Shared.Gauss Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {β γ : Type}

def WpRun (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (p : Dn G γ)
    (z : Hosts G × Lower k last × List Point) (P : γ → Hosts G × Lower k last × List Point → Prop) : Prop :=
  ∀ r z', Approvals.Path (GateRun k last X) p z r z' → P r z'

section
variable {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables}
  {z : Hosts G × Lower k last × List Point} {P : γ → Hosts G × Lower k last × List Point → Prop}
theorem wpRun_pure (a : γ) : WpRun k last X (pure a) z P ↔ P a z :=
  ⟨fun u => u a z ⟨rfl, rfl⟩, fun u r z' ⟨e, e'⟩ => by subst e e'; exact u⟩
theorem wpRun_bind {α : Type} (p : Dn G α) (f : α → Dn G γ) :
    WpRun k last X (p >>= f) z P ↔ WpRun k last X p z fun a z₁ => WpRun k last X (f a) z₁ P := by
  unfold WpRun; simp only [path_bind]
  exact ⟨fun u a z₁ v r z' w => u r z' ⟨a, z₁, v, w⟩, fun u r z' ⟨a, z₁, v, w⟩ => u a z₁ v r z' w⟩
theorem wpRun_map {α : Type} (f : α → γ) (p : Dn G α) : WpRun k last X (f <$> p) z P ↔ WpRun k last X p z fun a => P (f a) := by
  rw [← bind_pure_comp, wpRun_bind]; simp only [wpRun_pure]
theorem wpRun_real (x : ByteMove G) {P : ByteMove.Reply x → Hosts G × Lower k last × List Point → Prop} :
    WpRun k last X (real x) z P ↔ ∀ r z', GateRun k last X (.inl (.inr x)) z r z' → P r z' :=
  ⟨fun u r z' v => u r z' ⟨r, z', v, rfl, rfl⟩, fun u r z' w => by obtain ⟨y, z₁, v, e, e'⟩ := w; subst e; subst e'; exact u _ _ v⟩
theorem WpRun.mono {p : Dn G γ} {P'} (u : WpRun k last X p z P) (v : ∀ r z', P r z' → P' r z') : WpRun k last X p z P' :=
  fun _ _ w => v _ _ (u _ _ w)
end

def hashAtX (X : Tables) (s : String) (parts : List Bytes) : Bytes := List.ofFn (X.call (.hash (encode (label s :: parts))))
def RunOf.digestAt (X : Tables) (r : RunOf G) (common : Bytes) : RunOf G :=
  let rid := if r.round = 1 then hashAtX X "rid" (r.parts ++ pieces (.replicate (common.length / 64) 64) common) else r.sid
  { r with sid := rid, transcript := hashAtX X "view" [if r.round = 1 then rid else r.transcript, common] }
def keyAtX (X : Tables) (rho : Key) (T : Vec 6 Fq) : Bytes :=
  hashAtX X "key" [List.ofFn rho, packT T, hashAtX X "image" [packT ((X.ora (.a rho)).app fun n => (ofQ (Moulin.Engine.nth T) n).2)]]
def keyHashPt (X : Tables) (rho : Key) (T : Vec 6 Fq) : Point :=
  Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T])))

theorem lowerProg_fn (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (f : Fun) (b : Lower k last) :
    (raise ((onBytesFed k last).host (.fn f) b)).via (toPointB k last) = (fun v => (v, b)) <$> ptCall f := by
  obtain ⟨⟨ws, ⟨⟩, w⟩, sfl, rg⟩ := b
  erw [onBytesFed_fn k last f ws w sfl rg]
  erw [raise, via_map, via_map]
  congr 1
  simp only [right_eq_via]
  repeat erw [via_via]
  refine via_clean' _ ?_ ?_ f
  · intro z; rfl
  · intro f hf; rfl
theorem lowerAct_fn {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {f : Fun} {b b' : Lower k last}
    {l l' : List Point} {y : f.Ans} (h : LowerAct k last X (.fn f) (b, l) y (b', l')) :
    y = X.call f ∧ b' = b ∧ ∃ q, l' = l ++ q := by
  obtain ⟨pts, hm, hl⟩ := h
  have hm2 := tracedAt_mem_of_eq X.pt (lowerProg_fn k last f b) _ _ hm
  obtain ⟨v, hv, e⟩ := tracedAt_map_mem X.pt _ _ _ _ hm2
  have hv2 : v ∈ (fixed X.pt (ptCall f)).support := by
    rw [← tracedAt_fst]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨(v, pts), hv, rfl⟩
  rw [fixed_ptCall, PMF.support_pure, Set.mem_singleton_iff] at hv2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨hv2, rfl, pts, hl⟩
theorem lowerAct_hash {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {y : Bytes}
    {b b' : Lower k last} {l l' : List Point} {v : Common.Dig} (h : LowerAct k last X (.fn (.hash y)) (b, l) v (b', l')) :
    v = X.call (.hash y) ∧ b' = b ∧ l' = l ++ [Sum.inr (Fun.hash y)] := by
  obtain ⟨pts, hm, hl⟩ := h
  have hm2 := tracedAt_mem_of_eq X.pt (lowerProg_fn k last (.hash y) b) _ _ hm
  have e : ((fun v => (v, b)) <$> ptCall (.hash y) : Prog Point Point.Ans (Common.Dig × Lower k last)) =
      Prog.ask (Sum.inr (Fun.hash y) : Point) fun v => Prog.ret (v, b) := rfl
  rw [e] at hm2
  simp only [tracedAt, PMF.support_map, PMF.support_pure, Set.image_singleton, Set.mem_singleton_iff] at hm2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm2
  exact ⟨rfl, rfl, hl⟩
theorem lowerAct_ora {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {z : Moulin.Proof.Box.Ora}
    {b b' : Lower k last} {l l' : List Point} {y : z.Ans} (h : LowerAct k last X (.ora z) (b, l) y (b', l')) :
    y = X.ora z ∧ b' = b ∧ l' = l ++ [Sum.inl z] := by
  obtain ⟨pts, hm, hl⟩ := h
  obtain ⟨⟨ws, ⟨⟩, w⟩, sfl, rg⟩ := b
  have e : (raise ((onBytesFed k last).host (.ora z) ((ws, (), w), sfl, rg))).via (toPointB k last) =
      Prog.ask (Sum.inl z : Point) fun v => Prog.ret (v, ((ws, (), w), sfl, rg)) := by
    erw [onBytesFed_ora k last z ws w (sfl, rg)]; rfl
  have hm2 := tracedAt_mem_of_eq X.pt e _ _ hm
  simp only [tracedAt, PMF.support_map, PMF.support_pure, Set.image_singleton, Set.mem_singleton_iff] at hm2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm2
  exact ⟨rfl, rfl, hl⟩

theorem gateRun_fn {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {f : Fun} {d d' : Hosts G}
    {b b' : Lower k last} {l l' : List Point} {r : f.Ans}
    (h : GateRun k last X (.inl (.inr (.fn f))) (d, b, l) r (d', b', l')) : r = X.call f ∧ d' = d ∧ b' = b ∧ ∃ q, l' = l ++ q := by
  obtain ⟨y, ⟨b1, l1⟩, hact, e1, e2⟩ := h
  obtain ⟨ey, eb, q, eq⟩ := lowerAct_fn hact
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  exact ⟨ey, rfl, eb, q, eq⟩
theorem gateRun_hash {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {y : Bytes}
    {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {r : Common.Dig}
    (h : GateRun k last X (.inl (.inr (.fn (.hash y)))) (d, b, l) r (d', b', l')) :
    r = X.call (.hash y) ∧ d' = d ∧ b' = b ∧ l' = l ++ [Sum.inr (Fun.hash y)] := by
  obtain ⟨v, ⟨b1, l1⟩, hact, e1, e2⟩ := h
  obtain ⟨ey, eb, eq⟩ := lowerAct_hash hact
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  exact ⟨ey, rfl, eb, eq⟩
theorem gateRun_ora {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {z : Moulin.Proof.Box.Ora}
    {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {r : z.Ans}
    (h : GateRun k last X (.inl (.inr (.ora z))) (d, b, l) r (d', b', l')) : r = X.ora z ∧ d' = d ∧ b' = b ∧ l' = l ++ [Sum.inl z] := by
  obtain ⟨y, ⟨b1, l1⟩, hact, e1, e2⟩ := h
  obtain ⟨ey, eb, eq⟩ := lowerAct_ora hact
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  exact ⟨ey, rfl, eb, eq⟩
theorem gateRun_hedge {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {y0 : Bytes} {n : ℕ}
    {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {r : ByteMove.Reply (G := G) (.hedge y0 n)}
    (h : GateRun k last X (.inl (.inr (.hedge y0 n))) (d, b, l) r (d', b', l')) : d' = d ∧ LowerAct k last X (.hedge y0 n) (b, l) r (b', l') := by
  obtain ⟨y, ⟨b1, l1⟩, hact, e1, e2⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  exact ⟨rfl, hact⟩
theorem gateRun_reply {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {c : ℕ} {cm pr : Bytes}
    {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {r : ByteMove.Reply (G := G) (.reply c cm pr)}
    (h : GateRun k last X (.inl (.inr (.reply c cm pr))) (d, b, l) r (d', b', l')) :
    Approvals.Path (LowerAct k last X) (respond k c cm pr d) (b, l) (r, d') (b', l') := h

section
variable {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables}
theorem path_real {x : ByteMove G} {z z' : Hosts G × Lower k last × List Point} {r : ByteMove.Reply x}
    (h : Approvals.Path (GateRun k last X) (real x) z r z') : GateRun k last X (.inl (.inr x)) z r z' := by
  obtain ⟨y, z₁, v, e, e'⟩ := h; subst e; subst e'; exact v
theorem path_hashing {s : String} {parts : List Bytes} {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {v : Bytes}
    (h : Approvals.Path (GateRun k last X) (hashing s parts) (d, b, l) v (d', b', l')) :
    v = hashAtX X s parts ∧ d' = d ∧ b' = b ∧ ∃ q, l' = l ++ q := by
  unfold hashing at h
  rw [← bind_pure_comp, path_bind] at h
  obtain ⟨a, ⟨d1, b1, l1⟩, h1, h2⟩ := h
  obtain ⟨ea, ed, eb, q, eq⟩ := gateRun_fn (path_real h1)
  obtain ⟨e1, e2⟩ := h2
  obtain ⟨rfl, rfl, rfl⟩ : d' = d1 ∧ b' = b1 ∧ l' = l1 := by
    simp only [Prod.mk.injEq] at e2; exact ⟨e2.1, e2.2.1, e2.2.2⟩
  subst ea; subst ed; subst eb
  exact ⟨e1, rfl, rfl, q, eq⟩
theorem path_digest {rn r' : RunOf G} {cm : Bytes} {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point}
    (h : Approvals.Path (GateRun k last X) (rn.digest cm) (d, b, l) r' (d', b', l')) :
    r' = rn.digestAt X cm ∧ d' = d ∧ b' = b ∧ ∃ q, l' = l ++ q := by
  unfold RunOf.digest at h
  dsimp only at h
  have tail : ∀ (rid : Bytes) (d1 : Hosts G) (b1 : Lower k last) (l1 : List Point),
      Approvals.Path (GateRun k last X) (do
        let dg ← hashing "view" [if rn.round = 1 then rid else rn.transcript, cm]
        pure { rn with sid := rid, transcript := dg }) (d1, b1, l1) r' (d', b', l') →
      r' = { rn with sid := rid, transcript := hashAtX X "view" [if rn.round = 1 then rid else rn.transcript, cm] } ∧ d' = d1 ∧ b' = b1 ∧
        ∃ q, l' = l1 ++ q := by
    intro rid d1 b1 l1 h2
    rw [path_bind] at h2
    obtain ⟨dg, ⟨d2, b2, l2⟩, h3, h4⟩ := h2
    obtain ⟨edg, rfl, rfl, q2, rfl⟩ := path_hashing h3
    obtain ⟨e4, e5⟩ := h4
    simp only [Prod.mk.injEq] at e5
    obtain ⟨rfl, rfl, rfl⟩ := e5
    exact ⟨by rw [e4, edg], rfl, rfl, q2, rfl⟩
  by_cases hf : rn.round = 1
  · rw [if_pos hf, path_bind] at h
    obtain ⟨rid, ⟨d1, b1, l1⟩, h1, h2⟩ := h
    obtain ⟨erid, rfl, rfl, q1, rfl⟩ := path_hashing h1
    obtain ⟨e, rfl, rfl, q2, rfl⟩ := tail rid _ _ _ h2
    refine ⟨?_, rfl, rfl, q1 ++ q2, by simp⟩
    rw [e, erid]; unfold RunOf.digestAt; simp only [if_pos hf]
  · rw [if_neg hf, path_bind] at h
    obtain ⟨rid, ⟨d1, b1, l1⟩, h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := h1
    simp only [Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl, rfl⟩ := e2
    obtain ⟨e, rfl, rfl, q2, rfl⟩ := tail rid _ _ _ h2
    refine ⟨?_, rfl, rfl, q2, rfl⟩
    rw [e, e1]; unfold RunOf.digestAt; simp only [if_neg hf]
theorem path_pure_run {a : Type} {x : a} {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {r : a}
    (h : Approvals.Path (GateRun k last X) (pure x) (d, b, l) r (d', b', l')) : r = x ∧ d' = d ∧ b' = b ∧ ∃ q, l' = l ++ q := by
  obtain ⟨e1, e2⟩ := h
  simp only [Prod.mk.injEq] at e2
  exact ⟨e1, e2.1, e2.2.1, [], by rw [e2.2.2]; simp⟩
theorem path_keyed_digest {rn r' : RunOf G} {cm pr : Bytes} {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point}
    (h : Approvals.Path (GateRun k last X) ((fun x : RunOf G => x.keyed cm pr) <$> rn.digest cm) (d, b, l) r' (d', b', l')) :
    r' = (rn.digestAt X cm).keyed cm pr ∧ d' = d ∧ b' = b ∧ ∃ q, l' = l ++ q := by
  rw [← bind_pure_comp, path_bind] at h
  obtain ⟨r0, ⟨d5, b5, l5⟩, h5, e⟩ := h
  obtain ⟨er0, rfl, rfl, q, rfl⟩ := path_digest h5
  obtain ⟨e1, e2⟩ := e
  simp only [Prod.mk.injEq] at e2
  exact ⟨by rw [e1, er0], e2.1, e2.2.1, q, by rw [e2.2.2]⟩
theorem path_keyHashing {rho : Key} {T : Vec 6 Fq} {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {v : Bytes}
    (h : Approvals.Path (GateRun k last X) (keyHashing rho T) (d, b, l) v (d', b', l')) :
    v = keyAtX X rho T ∧ d' = d ∧ b' = b ∧ ∃ q, l' = l ++ q ∧ keyHashPt X rho T ∈ q := by
  unfold keyHashing at h
  rw [path_bind] at h
  obtain ⟨A, ⟨d1, b1, l1⟩, h1, h2⟩ := h
  obtain ⟨eA, rfl, rfl, rfl⟩ := gateRun_ora (path_real h1)
  rw [path_bind] at h2
  obtain ⟨im, ⟨d2, b2, l2⟩, h3, h4⟩ := h2
  obtain ⟨eim, rfl, rfl, q1, rfl⟩ := path_hashing h3
  obtain ⟨ev, -⟩ := path_hashing h4
  unfold hashing at h4
  rw [← bind_pure_comp, path_bind] at h4
  obtain ⟨a, ⟨d3, b3, l3⟩, h5, -, e6⟩ := h4
  obtain ⟨-, rfl, rfl, rfl⟩ := gateRun_hash (path_real h5)
  obtain ⟨rfl, e7⟩ := Prod.mk.inj e6
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e7
  subst eim eA
  exact ⟨ev, rfl, rfl, [Sum.inl (.a rho)] ++ q1 ++ [keyHashPt X rho T], by simp only [List.append_assoc]; rfl, by simp⟩
end

def StepPost (k : Kit G) (N : ℕ) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (s : St G)
    (d : Hosts G) (b : Lower k last) (l : List Point) (h : Party G) (bh : Handle) (cm pr : Bytes) (φ : ℕ) (f : Fault)
    (c : ℕ) (res : Shown × St G) (z' : Hosts G × Lower k last × List Point) : Prop :=
  match s.procs h with
  | none => res = (.word false, s) ∧ z' = (d, b, l)
  | some p =>
    if s.Passes k N h p (.step bh cm pr φ) ∧ c + 4 < 2 ^ 64 then
      let p1 : Proc G := { p with calls := p.calls + 1 }
      let s1 := s.put h p1
      match (if p1.dead ∨ bh.1 ≠ p1.number then none else p1.runs.lookup bh.2) with
      | none => res = (.sent none, s1) ∧ z' = (d, b, l)
      | some rn =>
        if rn.wire ≠ φ then res = (.sent none, s1) ∧ z' = (d, b, l)
        else if (rn.kind = 1 ∨ rn.kind = 4) ∧ φ = storesAt rn.kind ∧ (f.taken ∨ ¬ f.writes ∨ s1.Has h rn.storedUnder) then
          res = (.sent none, s1.put h (p1.dropOwner rn.owner)) ∧ z' = (d, b, l)
        else ∃ r1 b1 l1 y d2 b2 l2 q,
          LowerAct k last X (.hedge p1.hedge (upTo 3 c)) (b, l) r1 (b1, l1) ∧
          Approvals.Path (LowerAct k last X) (respond k rn.c cm pr d) (b1, l1) (y, d2) (b2, l2) ∧
          res = s1.after h p1 f bh.2 (if rn.kind = 5 then rn else (rn.digestAt X cm).keyed cm pr)
            (if (rn.kind = 1 ∨ rn.kind = 4) ∧ φ = storesAt rn.kind then
              keyAtX X ((rn.digestAt X cm).keyed cm pr).rho ((rn.digestAt X cm).keyed cm pr).t else []) cm pr y ∧
          z' = (d2, b2, l2 ++ q) ∧ ((rn.kind = 1 ∨ rn.kind = 4) ∧ φ = storesAt rn.kind →
            keyHashPt X ((rn.digestAt X cm).keyed cm pr).rho ((rn.digestAt X cm).keyed cm pr).t ∈ q)
    else res = (.word false, s) ∧ z' = (d, b, l)

theorem relay_step_post (k : Kit G) (N : ℕ) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (s : St G)
    (d : Hosts G) (b : Lower k last) (l : List Point) (h : Party G) (bh : Handle) (cm pr : Bytes) (φ : ℕ) (f : Fault)
    (c : ℕ) : WpRun k last X (St.ask k N s h (.step bh cm pr φ) f c) (d, b, l) (StepPost k N last X s d b l h bh cm pr φ f c) := by
  intro res z' hp
  unfold StepPost
  cases hsp : s.procs h with
  | none =>
    simp only [St.ask, hsp] at hp
    obtain ⟨e1, e2⟩ := hp
    exact ⟨e1, e2⟩
  | some p =>
    simp only
    have hx : (f.fails = true → ∀ d', Public.step bh cm pr φ ≠ .start d' ∧ Public.step bh cm pr φ ≠ .join d') :=
      fun _ _ => ⟨nofun, nofun⟩
    by_cases hpass : s.Passes k N h p (.step bh cm pr φ) ∧ c + 4 < 2 ^ 64
    · rw [if_pos hpass]
      simp only [St.ask, hsp, if_pos (⟨hpass.1, hpass.2, hx⟩ : _ ∧ _ ∧ _)] at hp
      unfold St.step at hp
      split at hp
      · rename_i hl
        simp only [hl]
        obtain ⟨e1, e2⟩ := hp
        exact ⟨e1, e2⟩
      · rename_i rn hl
        simp only [hl]
        split_ifs at hp ⊢
        all_goals first
          | (obtain ⟨e1, e2⟩ := hp; exact ⟨e1, e2⟩)
          | (exfalso; omega)
          | skip
        all_goals
          rw [path_bind] at hp
          obtain ⟨r1, ⟨d1, b1, l1⟩, h1, hp⟩ := hp
          obtain ⟨ed1, hlow⟩ := gateRun_hedge (path_real h1)
          subst ed1
          rw [path_bind] at hp
          obtain ⟨y, ⟨d2, b2, l2⟩, h2, hp⟩ := hp
          have hresp := gateRun_reply (path_real h2)
          try dsimp only at hp
          rw [path_bind] at hp
          obtain ⟨r', ⟨d3, b3, l3⟩, h3, hp⟩ := hp
          first
            | (obtain ⟨er', ed3, eb3, q3, el3⟩ := path_pure_run h3)
            | (obtain ⟨er', ed3, eb3, q3, el3⟩ := path_keyed_digest h3)
          subst er' el3
          rw [ed3, eb3] at hp
          try dsimp only at hp
          rw [path_bind] at hp
          obtain ⟨key, ⟨d4, b4, l4⟩, h4, hp⟩ := hp
          first
            | (obtain ⟨ek, ed4, eb4, q4, el4⟩ := path_pure_run h4)
            | (obtain ⟨ek, ed4, eb4, q4, el4, hq4⟩ := path_keyHashing h4)
          subst ek el4
          rw [ed4, eb4] at hp
          obtain ⟨e1, e2⟩ := hp
          refine ⟨r1, b1, l1, y, d2, b2, l2, q3 ++ q4, hlow, hresp, by rw [e1], by rw [e2]; simp, fun hc => ?_⟩
          first | exact absurd hc ‹_› | exact List.mem_append_right _ hq4
    · rw [if_neg hpass]
      simp only [St.ask, hsp, if_neg (fun u : _ ∧ _ ∧ _ => hpass ⟨u.1, u.2.1⟩)] at hp
      obtain ⟨e1, e2⟩ := hp
      exact ⟨e1, e2⟩
end Refine.MoulinMajorityFull
