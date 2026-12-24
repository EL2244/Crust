import Refine.Nunatak.Proof.Whole.HonestParts
import Refine.Nunatak.Proof.Whole.Sem
/-! # No slip comes in an honest first batch whose fresh bytes and keys differ, with no corrupt party or a corrupt dealer -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine.Delivery
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch

abbrev Rand := RandState gfField etaMac
abbrev Sent' := Request × Sid × Message gfField etaMac
/-- The keys of the MACs and digests of the batch. -/
def keysAt (Y : Scene) (rq : Request) : List B32 := keysOf 0 (Y.seed rq.plan.roles 0 (Y.name' rq)) ++
  keysOf 1 (Y.seed rq.plan.roles 1 (Y.name' rq)) ++ keysOf 2 (Y.seed rq.plan.roles 2 (Y.name' rq))
/-- No party is corrupt, or the dealer is. -/
def Mild (Y : Scene) (ρ : Roles) : Prop := Y.c.active = false ∨ Y.c = ⟨ρ 0, true⟩
/-- Those of these keys that the adversary lacks. -/
def hidAt (Y : Scene) (rq : Request) : List B32 :=
  if Y.c.active = true then keysOf 2 (Y.seed rq.plan.roles 2 (Y.name' rq)) else keysAt Y rq
structure Spotless (Y : Scene) (rq : Request) (D : List Sent') (z : Z) (s : Rand) : Prop where
  (slips : z.slips = []) (keys : ∀ k ∈ z.forgerKeys, k ∉ hidAt Y rq) (read : z.read = []) (names : ∀ x ∈ z.names, x.1 = rq)
  seeds : s.readSeeds = [] ∧ s.hiddenKeys = [] ∨ (∀ J, hiddenKey Y.c (rq.plan.roles (lacking J)) →
    (rq.plan.roles (lacking J), Y.name' rq) ∈ s.readSeeds) ∧ s.hiddenKeys = hidAt Y rq
  dealt : ¬ Y.c.At rq.plan.roles 0 → ∀ d ∈ D, d ∈ z.dealt
def Clean (Y : Scene) (rq : Request) (D : List Sent') (u : U) : Prop := Spotless Y rq D u.1.1 u.1.2 ∧ ¬ u.2
theorem Clean.on {Y rq D u} (h : Clean Y rq D u) : ¬ Off u := fun x => x.elim (· h.1.slips) h.2
variable {Y : Scene} {rq : Request} {D : List Sent'} {z : Z} {s : Rand} {u : U} {i : ℕ} {r : ERun}
variable (idle : Y.c.active = false) (old : rq.plan.old = []) (nd : (keysAt Y rq).Nodup)
include idle in
theorem hidden_all (p) : hiddenKey Y.c p := fun x => by rw [idle] at x; cases x
include idle in
theorem not_at' (ρ a) : ¬ Y.c.At ρ a := fun x => by have := x.1; rw [idle] at this; cases this
theorem src_hidden {p} (h : hiddenKey Y.c p) (rq sd s) : Y.hook.src p rq sd s =
    pure ((Y.C.Fw (Y.key p) sd).1, Wire.note s p rq sd (Y.C.Fw (Y.key p) sd).1) := by
  rw [Scene.key, if_pos h]; exact if_pos h
theorem src_open {p} (h : ¬ hiddenKey Y.c p) (rq sd s) : Y.hook.src p rq sd s = pure ((Y.C.Fw (Y.key p) sd).1, s) := by
  rw [Scene.key, if_neg h]; exact if_neg h
theorem Mild.common {ρ} (m : Mild Y ρ) : hiddenKey Y.c (ρ 0) := m.elim (hidden_all · _) fun e _ => by rw [e]
theorem Mild.signer {ρ} (m : Mild Y ρ) (j : Signer) : ¬ Y.c.At ρ (roleOf j) := m.elim (not_at' · _ _) fun e x => by
  rw [e] at x; exact (by decide : ∀ j : Signer, 0 ≠ roleOf j) j ((ρ.symm_apply_apply 0).symm.trans x.2)
include nd in
theorem hid_nodup : (hidAt Y rq).Nodup := by
  unfold hidAt; split
  exacts [(List.nodup_append.1 nd).2.1, nd]
include nd in
theorem Spotless.check (h : Spotless Y rq D z s) : z.keyCheck s.hiddenKeys = z := slip_not _ _ (by
  rcases h.seeds with e | e <;> rw [e.2]
  · simp
  · exact fun x => x.elim (fun ⟨k, a, b⟩ => h.keys k a b) (· (hid_nodup nd)))
include old in
theorem Spotless.named (h : Spotless Y rq D z s) (sd) : Spotless Y rq D (z.named rq sd) s := by
  have e : (if rq.plan.Ok then z.reads rq.plan else z) = z := by
    split
    · simp only [RState.reads, old, List.map_nil, List.append_nil]
    · rfl
  unfold RState.named
  dsimp only
  rw [e, slip_not _ _ (by
    rintro (⟨x, hx, -, n⟩ | ⟨x, -⟩)
    exacts [n (h.names x hx), by rw [h.read] at x; cases x])]
  exact ⟨h.slips, h.keys, h.read, fun x hx => (List.mem_append.1 hx).elim (h.names x) fun y => by rw [List.mem_singleton.1 y],
    h.seeds, h.dealt⟩
variable (mild : Mild Y rq.plan.roles)
include mild old nd in
theorem Spotless.seedsZ (h : Spotless Y rq D z s) : ∃ l s', Y.hook.seedsZ Y.c rq (Y.name' rq) z s =
    pure (fun J _ => Y.seed rq.plan.roles J (Y.name' rq), { z with forgerKeys := l }, s') ∧
      Spotless Y rq D { z with forgerKeys := l } s' := by
  have ne {J J' : Piece} (e : J ≠ J') : rq.plan.roles (lacking J) ≠ rq.plan.roles (lacking J') := fun x =>
    e ((by decide : ∀ J J' : Piece, lacking J = lacking J' → J = J') _ _ (rq.plan.roles.injective x))
  have n2 (J : Piece) : pieceLackedBy rq.plan.roles (rq.plan.roles (lacking J)) = J := by
    rw [pieceLackedBy, Equiv.symm_apply_apply]; revert J; decide
  let n (t : Rand) (J : Piece) := Wire.note t (rq.plan.roles (lacking J)) (some rq) (Y.name' rq) (Y.seed rq.plan.roles J (Y.name' rq))
  have grow (t J) (h : (rq.plan.roles (lacking J), Y.name' rq) ∉ t.readSeeds) :
      (n t J).hiddenKeys = t.hiddenKeys ++ keysOf J (Y.seed rq.plan.roles J (Y.name' rq)) ∧
      (n t J).readSeeds = t.readSeeds ++ [(rq.plan.roles (lacking J), Y.name' rq)] := by
    simp only [n, Wire.note, if_neg h, n2, and_self]
  have stay (t J) (h : (rq.plan.roles (lacking J), Y.name' rq) ∈ t.readSeeds) :
      (n t J).hiddenKeys = t.hiddenKeys ∧ (n t J).readSeeds = t.readSeeds := by
    simp only [n, Wire.note, if_pos h, and_self]
  rcases mild with idle | cor
  swap
  · have act : Y.c.active = true := by rw [cor]
    have hid : hidAt Y rq = keysOf 2 (Y.seed rq.plan.roles 2 (Y.name' rq)) := if_pos act
    have o (J : Piece) (x : J ≠ 2) : ¬ hiddenKey Y.c (rq.plan.roles (lacking J)) := fun y => ne x ((y act).trans (by rw [cor]; rfl))
    have two : hiddenKey Y.c (rq.plan.roles (lacking 2)) := Mild.common (.inr cor)
    have h' : Spotless Y rq D { z with forgerKeys := (z.forgerKeys ++ Nunatak.Engine.keysOf 0 (Y.seed rq.plan.roles 0 (Y.name' rq)) ++
        Nunatak.Engine.keysOf 1 (Y.seed rq.plan.roles 1 (Y.name' rq))) } (n s 2) := ⟨h.slips, fun k x y => by
      rw [List.append_assoc] at x
      exact (List.mem_append.1 x).elim (h.keys k · y) fun x => (List.nodup_append.1 nd).2.2 k x k (hid ▸ y) rfl, h.read, h.names,
      .inr (by
        have sole (J) (x : hiddenKey Y.c (rq.plan.roles (lacking J))) : J = 2 := by_contra (o J · x)
        rcases h.seeds with e | e
        · have a := grow s 2 (by simp [e.1])
          exact ⟨fun J x => by rw [sole J x, a.2]; simp, by rw [a.1, e.2, hid]; rfl⟩
        · have a := stay s 2 (e.1 2 two)
          exact ⟨fun J x => by rw [a.2]; exact e.1 J x, a.1.trans e.2⟩), h.dealt⟩
    refine ⟨_, _, ?_, h'⟩
    simp only [Hook.seedsZ, Hook.seeds, Hook.fetch, src_open (o 0 (by decide)), src_open (o 1 (by decide)), src_hidden two, old,
      List.foldlM_nil, pure_bind, RState.known, if_neg (o 0 (by decide)), if_neg (o 1 (by decide)), if_pos two, List.append_nil,
      List.find?_nil, Option.map_none, Option.getD_none, ite_self, if_true]
    exact congrArg Prog.ret (Prod.ext (funext fun J => by fin_cases J <;> rfl) (Prod.ext (h'.check nd) rfl))
  have hid : hidAt Y rq = keysAt Y rq := if_neg (by simp [idle])
  have all := hidden_all idle
  have h' : Spotless Y rq D z (n (n (n s 0) 1) 2) := ⟨h.slips, h.keys, h.read, h.names, .inr (by
    rcases h.seeds with e | e
    · have a := grow s 0 (by simp [e.1])
      have b := grow (n s 0) 1 (by
        rw [a.2, e.1]; exact fun x => ne (by decide) (Prod.mk.inj (List.mem_singleton.1 x)).1)
      have c := grow (n (n s 0) 1) 2 (by
        rw [b.2, a.2, e.1]
        exact fun x => (List.mem_append.1 x).elim (fun x => ne (by decide) (Prod.mk.inj (List.mem_singleton.1 x)).1)
          fun x => ne (by decide) (Prod.mk.inj (List.mem_singleton.1 x)).1)
      exact ⟨fun J _ => by rw [c.2, b.2, a.2]; fin_cases J <;> simp, by rw [c.1, b.1, a.1, e.2, hid]; rfl⟩
    · have a := stay s 0 (e.1 0 (all _))
      have b := stay (n s 0) 1 (a.2 ▸ e.1 1 (all _))
      have c := stay (n (n s 0) 1) 2 (b.2 ▸ a.2 ▸ e.1 2 (all _))
      exact ⟨fun J x => by rw [c.2, b.2, a.2]; exact e.1 J x, by rw [c.1, b.1, a.1, e.2]⟩), h.dealt⟩
  refine ⟨z.forgerKeys, _, ?_, h'⟩
  simp only [Hook.seedsZ, Hook.seeds, Hook.fetch, src_hidden (all _), old, List.foldlM_nil, pure_bind, RState.known,
    if_pos (hidden_all idle _), List.append_nil, List.find?_nil, Option.map_none, Option.getD_none, ite_self]
  exact congrArg Prog.ret (Prod.ext (funext fun J => by fin_cases J <;> rfl) (Prod.ext (h'.check nd) rfl))
theorem Spotless.answer (h : Spotless Y rq D z s) (y) :
    Leaves (fun r => Spotless Y rq D r.2.1 r.2.2) (Y.answer i y (z, s)) := by
  unfold Scene.answer Wire.answer
  split
  · rename_i v _ _
    by_cases e : hiddenKey Y.c (v.plan.roles 0)
    · erw [src_hidden e]
      exact ⟨h.slips, h.keys, h.read, h.names, h.seeds, h.dealt⟩
    · erw [src_open e]
      exact h
  · exact h
theorem Spotless.runs (h : Spotless Y rq D z s) (l) : Spotless Y rq D { z with runs := l } s :=
  ⟨h.slips, h.keys, h.read, h.names, h.seeds, h.dealt⟩
theorem clean_start {m : Plan} (old : m.old = []) (h : Clean Y rq D u) (e : u.1.1.runs = []) :
    Leaves (fun r => Clean Y rq D r.2) (Y.host (.inr (.pass (.start m) rfl)) u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  erw [host_pass]
  simp only [engine]
  split
  · intro n
    show Clean Y rq D ((({ (z.slip .fresh _).reads m with runs := _ }, s), f))
    rw [slip_not _ _ (by rw [show z.runs = [] from e]; simp)]
    exact ⟨⟨h.1.slips, h.1.keys, by simp [RState.reads, old, show z.read = [] from h.1.read], h.1.names, h.1.seeds, h.1.dealt⟩, h.2⟩
  · exact h
theorem clean_join {m : Plan} {n₁} (mild : Mild Y m.roles) (old : m.old = []) (h : ∀ rq, Clean Y rq D u) (e : ∀ r ∈ u.1.1.runs, r.own = n₁) :
    Leaves (fun r => ∀ y ∈ r.1, n₁ ≠ y.1 → (keysAt Y ⟨m, n₁, y.1⟩).Nodup → Clean Y ⟨m, n₁, y.1⟩ D r.2)
      (Y.host (.inr (.pass (.join m n₁) rfl)) u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  erw [host_pass]
  simp only [engine]
  split
  swap
  · exact nofun
  rw [leaves_map, leaves_bind]
  intro n
  by_cases c : n₁ ≠ n ∧ (keysAt Y ⟨m, n₁, n⟩).Nodup
  · obtain ⟨l, s', E, h'⟩ := ((h ⟨m, n₁, n⟩).1.named old (Y.name' ⟨m, n₁, n⟩)).seedsZ old c.2 mild
    show Leaves _ (Y.hook.ora _ s >>= _)
    rw [hook_ora, pure_bind]
    dsimp only
    rw [slip_not _ _ fun ⟨r, hr, x⟩ => c.1 ((e r hr).symm.trans x)]
    erw [E]
    rintro _ ⟨⟩ - -
    exact ⟨h'.runs _, (h ⟨m, n₁, n⟩).2⟩
  · obtain ⟨a, l, l', s', E, -⟩ := hook_seedsZ Y s ⟨m, n₁, n⟩ (Y.T.1 (.sid ⟨m, n₁, n⟩))
      ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨m, n₁, n⟩ (Y.T.1 (.sid ⟨m, n₁, n⟩)))
    show Leaves _ (Y.hook.ora _ s >>= _)
    rw [hook_ora, pure_bind]
    dsimp only
    rw [E]
    rintro _ ⟨⟩ x y
    exact absurd ⟨x, y⟩ c
include mild old nd
theorem clean_sid (h : Clean Y rq D u) : Leaves (fun r => Clean Y rq D r.2) (Y.host (.inl (.inr (.sid rq))) u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  show Clean Y rq D (((z.named rq (Y.name' rq)).keyCheck s.hiddenKeys, s), f)
  rw [(h.1.named old _).check nd]; exact ⟨h.1.named old _, h.2⟩
theorem clean_adopt (h : Clean Y rq D u) (hr : u.1.1.runs[i]? = some r) (e : rq = ⟨r.plan, r.own, rq.n₂⟩) :
    Leaves (fun r => Clean Y rq D r.2) (Y.host (.inr (.pass (.adopt i rq.n₂) rfl)) u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  generalize rq.n₂ = n₂ at e ⊢
  subst e
  obtain ⟨l, s', E, h'⟩ := (h.1.named old (Y.name' _)).seedsZ old nd mild
  erw [host_pass]
  simp only [engine, show z.runs[i]? = some r from hr]
  split
  · rw [hook_ora, pure_bind]
    dsimp only
    erw [E]
    exact ⟨h'.runs _, h.2⟩
  · exact h
theorem clean_deal (h : Clean Y rq D u) (t₁ t₂) : Leaves (fun r => ∀ o ∈ r.1, Clean Y rq [(rq, Y.name' rq, o)] r.2)
    (Y.host (.inr (.pass (.deal rq t₁ t₂) rfl)) u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  obtain ⟨l, s', E, h'⟩ := (h.1.named old (Y.name' rq)).seedsZ old nd mild
  erw [host_pass]
  simp only [engine]
  split
  swap
  · exact nofun
  rw [hook_ora, pure_bind]
  dsimp only
  erw [E]
  rw [pure_bind]
  dsimp only
  split
  swap
  · exact nofun
  rw [hook_run Y _ (noDraw_dealer _ _ _ _ _ _ _)]
  rintro _ ⟨⟩
  exact ⟨⟨h'.slips, h'.keys, h'.read, h'.names, h'.seeds, fun _ d hd => List.mem_append_right _ hd⟩, h.2⟩
variable (h : Clean Y rq D u) (hr : u.1.1.runs[i]? = some r) (hq : r.request = some rq) (hs : r.sid = some (Y.name' rq))
include h hr hq hs
theorem clean_key : Leaves (fun r => Clean Y rq D r.2) (Y.host (.inr (.pass (.onlineKey i) rfl)) u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  obtain ⟨l, s', E, h'⟩ := h.1.seedsZ old nd mild
  erw [host_pass]
  simp only [engine, show z.runs[i]? = some r from hr, hq, hs]
  erw [E]
  exact ⟨h', h.2⟩
theorem clean_part (x : Got) (mac : B32) (g : ∃ d ∈ D, d.1 = rq ∧ d.2.1 = Y.name' rq ∧ match x with
      | .inl p => d.2.2.1 = (p.restrict rq, mac) | .inr p => d.2.2.2 = (p.restrict rq, mac)) :
    Leaves (fun r => Clean Y rq D r.2) (Y.host (.inr (.part i x mac)) u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  obtain ⟨l, s', E, h'⟩ := h.1.seedsZ old nd mild
  obtain ⟨d, hd, g⟩ := g
  have H : Y.host (.inr (.part i x mac)) ((z, s), f) = engine Y.hook Y.K.a.2 Y.c Y.K.piece
      (.inr (.part i x mac)) (z, s) >>= fun y => (fun r => (r.1, (r.2, f))) <$> Y.answer i y.1 y.2 := rfl
  rw [H, leaves_bind]
  refine leaves_mono (P := fun y => Spotless Y rq D y.2.1 y.2.2) ?_ fun y a =>
    leaves_map.2 (leaves_mono (a.answer y.1) fun _ b => ⟨b, h.2⟩)
  simp only [engine, show z.runs[i]? = some r from hr, hq, hs]
  cases x <;>
  · dsimp only
    split
    swap
    · exact h.1
    erw [E]
    rw [pure_bind]
    dsimp only
    rw [hook_run Y _ (noDraw_ask _), pure_bind]
    dsimp only
    rw [slip_not _ _ fun x => x.2 fun y => ⟨d, h'.dealt y d hd, g⟩]
    split
    · rw [hook_run Y _ (Whole.noDraw_digests _ _), pure_bind]
      dsimp only
      split
      · rw [hook_run Y _ (Whole.noDraw_send _ _ _)]; exact h'.runs _
      · exact h'.runs _
    · exact h'.runs _
theorem clean_bytes {P gs} (hP : r.st.part = some P) (hg : r.gs = some gs) (live : r.st.failed = false ∧ r.done = false) {x b}
    (e : Y.unwrap ⟨Y.name' rq, r.me, rq.plan, gs, r.st.mine, r.st.theirs, true⟩ x = some b)
    (sent : Wire.Sent u.1.1 ⟨Y.name' rq, r.me, rq.plan, gs, r.st.mine, r.st.theirs, true⟩ b)
    (coin : ∀ x ∈ b.coin, x.1 = Nunatak.Engine.shown ((Y.seed rq.plan.roles (pieceOf (1 - r.me)) (Y.name' rq)).coins r.me)
      (five (Inputs.coinsIn r.st).length))
    (rel : ∀ st, ¬ falseDealerAt Y.c Y.K.a.2 u.1.1 (fun J _ => Y.seed rq.plan.roles J (Y.name' rq)) rq (Y.name' rq) { r with st := st } P) :
    Leaves (fun r => Clean Y rq D r.2) (Y.host (.inr (.bytes i x)) u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  have hr : z.runs[i]? = some r := hr
  have hv : z.runs[i]?.bind Run.view = some ⟨Y.name' rq, r.me, rq.plan, gs, r.st.mine, r.st.theirs, true⟩ := by
    simp [hr, Run.view, hs, hg, live.1, live.2, plan_of_request hq]
  obtain ⟨l, s', E, h'⟩ := Spotless.seedsZ (s := Wire.note s (rq.plan.roles 0) none (Y.name' rq)
    (Y.C.Fw (Y.key (rq.plan.roles 0)) (Y.name' rq)).1) old nd mild
    ⟨h.1.slips, h.1.keys, h.1.read, h.1.names, h.1.seeds, h.1.dealt⟩
  simp only [Wire.host]
  rw [hv, hr]
  dsimp only
  rw [if_pos rfl]
  erw [src_hidden mild.common]
  rw [pure_bind]
  erw [unwrap_eq (crateCode Y.h) Y.T.2 _ (Y.pads rq.plan.roles) _ x]
  rw [pure_bind]
  dsimp only
  rw [show unwrapV (crateCode Y.h) Y.T.2 (Y.C.Fw (Y.key (rq.plan.roles 0)) (Y.name' rq)).1.exchangeMac (Y.pads rq.plan.roles) _ x =
    some b from e]
  dsimp only
  rw [leaves_bind]
  refine leaves_mono (P := fun y => Spotless Y rq D y.2.1 y.2.2) ?_ fun y a =>
    leaves_map.2 (leaves_mono (a.answer y.1) fun _ b => ⟨b, fun x => x.elim h.2 fun y => y.2 sent⟩)
  unfold RState.takeBody
  simp only [hq, hs, hP]
  rw [if_pos ⟨by simp [live.1], by simp [live.2]⟩]
  erw [E]
  rw [pure_bind]
  dsimp only
  erw [hook_run Y _ (Whole.noDraw_take _ _ _ _)]
  rw [pure_bind]
  dsimp only
  rw [slip_not _ .coin fun x => x.2 coin, slip_not _ .dealerRel fun x => rel _ x.2,
    slip_not _ .signerRel fun x => mild.signer _ x.2.1]
  have k {z' : Z} {t : Rand} (a : z'.slips = z.slips ∧ z'.forgerKeys = l ∧ z'.read = z.read ∧ z'.names = z.names ∧
      z'.dealt = z.dealt) (b : t.readSeeds = s'.readSeeds ∧ t.hiddenKeys = s'.hiddenKeys) : Spotless Y rq D z' t :=
    ⟨a.1.trans h'.slips, a.2.1 ▸ h'.keys, a.2.2.1.trans h'.read, a.2.2.2.1 ▸ h'.names, b.1 ▸ b.2 ▸ h'.seeds, a.2.2.2.2 ▸ h'.dealt⟩
  split
  · show Spotless Y rq D (if _ then _ else _) _
    split <;> exact k ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
  · split
    · split <;> exact k ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
    · exact k ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
omit mild old h hr hq hs in
/-- A call of the forger under a key that it holds. -/
theorem clean_oracle {x : Call gfField etaMac} (h : Clean Y rq D u)
    (k : match x with | .digest k .. | .mac k _ => k ∉ hidAt Y rq | .sid _ => False | _ => True) :
    Leaves (fun r => Clean Y rq D r.2) (Y.host (.inl (.inr x)) u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  have more {a} (y : a ∉ hidAt Y rq) : Spotless Y rq D { z with forgerKeys := z.forgerKeys ++ [a] } s :=
    ⟨h.1.slips, fun b x => (List.mem_append.1 x).elim (h.1.keys b) fun x => List.mem_singleton.1 x ▸ y, h.1.read, h.1.names,
      h.1.seeds, h.1.dealt⟩
  cases x with
  | sid => exact k.elim
  | digest | mac => exact ⟨((more k).check nd).symm ▸ more k, h.2⟩
  | _ => exact ⟨(h.1.check nd).symm ▸ h.1, h.2⟩

end Refine.Nunatak.Whole
