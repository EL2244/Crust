import Gyre.Records.Quantum.Proof.FollowTakeRun
/-! # The move take of Follows -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) {Γ : Suite} (H : Bytes → Out) (E : Rho → Mat)
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}

theorem opens_shadow (G : Γ.Good) (x : Proc p π) (a b c) (bt V) (W : View p) :
    opens (({ x with s1 := a, mine := b, points := c } : Proc p π).plan Γ H E bt V) W = opens (x.plan Γ H E bt V) W :=
  opens_congr (plan_shadow G H E x a b c bt V) W
theorem shareNode_shadow (G : Γ.Good) (s) (x : Proc p π) (a b c) (bt V w) :
    shareNode Γ H E (cut T s) { x with s1 := a, mine := b, points := c } bt V w = shareNode Γ H E T x bt V w := by
  unfold shareNode; rw [(place_shadow G H E x a b c).1, opens_shadow H E G]; rfl
theorem shareD_shadow (G : Γ.Good) (s) (x : Proc p π) (a b c) (bt V P) :
    shareD Γ H E (cut T s) { x with s1 := a, mine := b, points := c } bt V P = shareD Γ H E T x bt V P := by
  funext i; unfold shareD; rw [shareNode_shadow H E G]; rfl
theorem sievedT_shadow (G : Γ.Good) (R : Rel T z ω u v) {n x a b c} (hx : u.1.state.procs[n]? = some x)
    (hx' : v.1.state.procs[n]? = some { x with s1 := a, mine := b, points := c }) {bt V} (hb : x.batch = some bt) (hs : x.seen = some V) (s P τ) :
    sievedT Γ H E (cut T s) v.1 n P τ = sievedT Γ H E T u.1 n P τ := by
  have e₁ := shareD_shadow (T := T) H E G s x a b c bt V P
  have ep : ({ x with s1 := a, mine := b, points := c } : Proc p π).party = x.party := rfl
  have eb : ({ x with s1 := a, mine := b, points := c } : Proc p π).batch = some bt := hb
  have en : ({ x with s1 := a, mine := b, points := c } : Proc p π).num = x.num := rfl
  have es : live ({ x with s1 := a, mine := b, points := c } : Proc p π) = live x := rfl
  generalize ({ x with s1 := a, mine := b, points := c } : Proc p π) = x' at e₁ hx' ep eb en es
  have hl : live x = none ∨ live x = some V := by unfold live; split <;> simp [hs]
  rcases hl with hl | hl <;> simp only [sievedT, hx, hx', hb, hl, eb, es]
  rw [R.opened, e₁, valid'_shadow R x x' ep, ep, en]
theorem show_shape {c c' : Plan Fq} (h : c.map (fun _ => PUnit.unit) = c'.map fun _ => PUnit.unit) {v note k} (e : c = .show v note k) :
    ∃ v' k', c' = .show v' note k' ∧ v'.length = v.length ∧ ∀ o, (k o).map (fun _ => PUnit.unit) = (k' o).map fun _ => PUnit.unit := by
  subst e
  cases c' <;> simp only [Plan.map, reduceCtorEq] at h
  obtain ⟨h₁, rfl, h₃⟩ := Plan.show.inj h
  exact ⟨_, _, rfl, by simpa using (congrArg List.length h₁).symm, congrFun h₃⟩
theorem store_shape {c c' : Plan Fq} (h : c.map (fun _ => PUnit.unit) = c'.map fun _ => PUnit.unit) (o) :
    (storeOf c o).map (fun k => (k.1, k.2.1)) = (storeOf c' o).map fun k => (k.1, k.2.1) := by
  by_cases a : ∃ v note k, c = .show v note k
  · obtain ⟨v, note, k, e⟩ := a
    obtain ⟨v', k', e', -, h₃⟩ := show_shape h e
    have := h₃ o
    simp only [storeOf, e, e']
    generalize k o = d at this; generalize k' o = d' at this
    cases d <;> cases d' <;> simp only [Plan.map, reduceCtorEq] at this <;> try rfl
    obtain ⟨rfl, rfl, -⟩ := Plan.store.inj this; rfl
  · have a' : ¬ ∃ v note k, c' = .show v note k := fun ⟨_, _, _, e⟩ => let ⟨_, _, e', _⟩ := show_shape h.symm e; a ⟨_, _, _, e'⟩
    cases c <;> cases c' <;> first | rfl | exact (a ⟨_, _, _, rfl⟩).elim | exact (a' ⟨_, _, _, rfl⟩).elim
theorem takeOk_shadow (G : Γ.Good) (R : Rel T z ω u v) (x : Proc p π) (a b c) (ν ν' s bt V P τ) :
    TakeOk enc Γ H E (cut T s) z ν True v.1 v.1.book { x with s1 := a, mine := b, points := c } bt V P τ ↔
      TakeOk enc Γ H E T z ν' True u.1 u.1.book x bt V P τ := by
  unfold TakeOk
  rw [shareD_shadow H E G, R.book, validV_cut enc s u.1 v.1 R.dealt ν ν' u.1.book x a b c]
  refine and_congr ⟨fun ⟨_, _, _, e, l⟩ => ?_, fun ⟨_, _, _, e, l⟩ => ?_⟩ Iff.rfl
  · obtain ⟨_, _, e', l', -⟩ := show_shape (place_shadow G H E x a b c).2 e; exact ⟨_, _, _, e', l.trans l'.symm⟩
  · obtain ⟨_, _, e', l', -⟩ := show_shape (place_shadow G H E x a b c).2.symm e; exact ⟨_, _, _, e', l.trans l'.symm⟩
theorem says_shares {l l' : Log p π} (sub : l ⊆ l') (hc : ¬ Clash l') {sid d V k b w} {a : Late.Claim (kinds p π)}
    (hN : (.statement k sid V b, d) ∈ l') (hb : (.body w, b) ∈ l') (h : Says l sid d a) : a = .shares V b := by
  cases a with
  | vouch V' =>
    obtain ⟨k', h', -⟩ := h
    obtain ⟨-, -, -, e⟩ := Node.statement.inj (same hc (sub h') hN)
    subst e; exact (nonzero hc hb).elim
  | shares V' b' =>
    obtain ⟨k', w', h₁, -⟩ := h
    obtain ⟨-, -, e, e'⟩ := Node.statement.inj (same hc (sub h₁) hN)
    rw [e, e']
  | vote =>
    obtain ⟨-, -, -, e⟩ := Node.statement.inj (same hc (sub h) hN)
    subst e; exact (nonzero hc hb).elim
variable {enc} in
/-- A process of game 3 that said the digest makes its party count for the claim in the late game. -/
theorem said_counts [Inhabited π.kem.EK] (R : Rel T z ω u v) (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (hν : Function.Injective ω.2)
    (hc : ¬ Clash u.2) {sid M i w d} {a : Late.Claim (kinds p π)} (hM : (M i).isSome) (hw : Dealer u.1.state sid i w) (hd : d ∈ w.said)
    (ha : ∀ a', Says u.2 sid d a' → a' = a) : v.2.valid sid M a i := by
  obtain ⟨kk, hkk⟩ := List.getElem?_of_mem hw.1
  obtain ⟨bw, hbw, e⟩ := Option.map_eq_some_iff.1 hw.2.2
  obtain ⟨yw, hyw, tw⟩ := R.procs kk w hkk
  refine ⟨hM, .inr ⟨(yw, kk), ?_, ?_⟩⟩
  · rw [← hw.2.1, ← e]; exact R.member S hν hc hkk hyw hbw
  · obtain ⟨a', ha', b', hb', e'⟩ := forall₂_left tw.said hd
    cases hbw.symm.trans hb'
    exact List.mem_map.2 ⟨a', ha', ha _ (e ▸ e')⟩
theorem twins_went {l l' : Log p π} {s : Late.State (kinds p π)} {x : Proc p π} {y : Late.Proc (kinds p π)} (tw : Twins l s x y)
    (sub : l ⊆ l') {V : Seen p} {VL : Late.Seen (kinds p π)} (hs : x.seen = some V) (hys : y.seen = some VL) (e ps ll) :
    Twins l' { s with procs := ps, log := ll } (went T x V e) (lwent T y VL e) := by
  have hsee := tw.seen
  rw [hs, hys] at hsee
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsee
  obtain ⟨e₁, e₂, e₃⟩ := hsee
  refine { tw.mono sub with share := tw.share, line := tw.line, gave := tw.gave, seen := ?_, views := ?_ }
  · simp only [lwent, went, Option.map_some, e₁, e₂, e₃]
  · intro a ha
    have := tw.views a ha
    rw [hys] at this
    exact this.trans (List.prefix_append _ _)
theorem told_went {x : Proc p π} {V} (hs : x.seen = some V) (e) : Told x → Told (went T x V e) :=
  told_append hs rfl (List.subset_append_left _ _)
/-- New shares on all three disks. -/
theorem Rel.keep (R : Rel T z ω u v) {l' : Log p π} (sub : u.2 ⊆ l') {d d' : List (Held p π × Vec 5 Fq)} {dL : List (Late.Share (kinds p π))}
    (h₁ : d'.map (·.1) = d.map (·.1)) (h₂ : List.Forall₂ Paired d dL) :
    Rel T z ω ({ u.1 with state := { u.1.state with disk := u.1.state.disk ++ d } }, l')
      ({ v.1 with state := { v.1.state with disk := v.1.state.disk ++ d' } }, { v.2 with disk := v.2.disk ++ dL }) := by
  have R' := Rel.mono_log (m := u.1) sub R
  refine { R' with state := ?_, shares := ?_, procs := fun n x hx => ?_, disk := List.rel_append R.disk h₂ }
  · have := R.state; simp only at this ⊢; rw [this]
  · simp only [List.map_append, R.shares, h₁]
  · obtain ⟨y, hy, tw⟩ := R'.procs n x hx
    exact ⟨y, hy, tw.grow (List.prefix_append _ _) (List.prefix_refl _) (List.Subset.refl _)⟩
theorem step_take : Step.Take := by
  intro p π _ T z ω enc mat Γ G H E hF hz hν n P τ u v hc ht S R
  have he : Function.Injective enc := hF.2.2.2
  refine mirrors_of T z ω enc mat Γ H E (.take n P τ) hc ht ?_
  rw [moveAt_take, mimic_take, sim_bind, sim_run T z ω mat Γ H E v.1 _ 0 v.2 []]
  rcases R.active n with ⟨x, a, bb, cc, b, V, hx, hx', hb, hh, hs⟩ | idle
  swap
  · obtain ⟨l₁, e₁, s₁, -⟩ := gives_take_idle (T := T) (z := z) (ν := nth ω.2) (inlaid := True) enc mat Γ H E z.public P τ (idle _ (.inl rfl)) u.2
    obtain ⟨l₂, e₂, -⟩ := gives_take_idle (T := cut T v.2) (z := z) (ν := 0) (inlaid := True) enc mat Γ H E z.public P τ (idle _ (.inr rfl)) []
    rw [e₁, e₂]; simp only [map_pure, pure_bind]
    exact after_cp mat Γ H E _ ({}, u.1.state) ({}, v.1.state) l₁ fun _ => ⟨rfl, .inl ⟨rfl, R.mono_log s₁.subset⟩⟩
  obtain ⟨l₁, e₁, s₁, a₁, b₁⟩ := gives_take (T := T) (z := z) (ν := nth ω.2) (inlaid := True) enc mat Γ H E z.public P τ hx hb hh hs u.2
  obtain ⟨l₂, e₂, -⟩ := gives_take (T := cut T v.2) (z := z) (ν := 0) (inlaid := True) enc mat Γ H E z.public P τ hx' hb hh hs []
  rw [e₁, e₂]; simp only [map_pure, pure_bind]
  refine after_cp mat Γ H E _ _ _ l₁ fun hc' => ?_
  rw [sievedT_shadow H E G R hx hx' hb hs]
  have iff := takeOk_shadow enc H E G R x a bb cc 0 (nth ω.2) v.2 b V P (sievedT Γ H E T u.1 n P τ)
  by_cases ok : TakeOk enc Γ H E T z (nth ω.2) True u.1 u.1.book x b V P (sievedT Γ H E T u.1 n P τ)
  swap
  · rw [if_neg ok, if_neg (mt iff.1 ok)]; exact ⟨rfl, .inl ⟨rfl, R.mono_log s₁.subset⟩⟩
  rw [if_pos ok, if_pos (iff.2 ok)]
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have hsee := tw.seen
  rw [hs] at hsee
  obtain ⟨VL, hys, eV⟩ := Option.map_eq_some_iff.1 hsee
  have hVL : VL.V = V.V := (Prod.mk.inj (Prod.mk.inj eV).2).2
  have hpl : Late.place Γ H E v.2 y = place Γ H E x := place_twin Γ H E tw fun _ => by rw [hb]; rfl
  have hxm := List.mem_of_getElem? hx
  have F := S.procs n x hx
  have cl (i) (a') (h : Says u.2 b.sid (shareD Γ H E T x b V P i) a') : a' = .shares V.V (T.hash (.body (P.map (x.duty.who.com.at · i)))) :=
    says_shares s₁.subset hc' (a₁ _ (.inl ⟨i, .inr rfl⟩)) (a₁ _ (.inl ⟨i, .inl rfl⟩)) h
  obtain ⟨⟨w, note, k, hk, hl⟩, hcut, hd, hcount⟩ := id ok
  have own : v.2.valid b.sid b.M (.shares V.V (T.hash (.body (P.map (x.duty.who.com.at · x.party))))) x.party :=
    said_counts R S hν hc (Option.isSome_iff_exists.2 ⟨_, (F.listed b hb).2.1⟩) ⟨hxm, rfl, by rw [hb]; rfl⟩ hd (cl _)
  have q := lq_take (T := T) (z := z) mat Γ H E ω (sid := b.sid) (M := b.M) P hy (by rw [tw.batch, hb]; rfl) (tw.halted.trans hh) hys (hpl ▸ hk)
    (c := (x.duty.who, none, Moving.counts x.duty.job))
    (fun _ _ _ e => by obtain ⟨_, e'⟩ := Moving.store_keygen hk e; rw [tw.job, job', e'] <;> rfl) (by
    rw [hVL, tw.party, tw.com]
    refine ⟨hl, hcut, own, hcount.trans (card_le_card fun i hi => ?_)⟩
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_insert.1 hi with rfl | hi
    · exact own
    obtain ⟨hM, hτ⟩ := (mem_filter.1 hi).2
    by_cases hC : i ∈ p.C
    · exact ⟨hM, .inl hC⟩
    have hop : (b.sid, x.num x.party) ∉ u.1.opened := fun h => by
      have := Moving.opened_halted S (apart_of hν) hc hxm hb h; rw [hh] at this; cases this
    simp only [sievedT, hx, hb, live, hh, hs, Bool.false_eq_true, if_false, if_neg hop] at hτ
    rcases hv : valid' u.1.state x b (shareD Γ H E T x b V P) τ i with _ | t | sg
    · rw [hv] at hτ; exact hτ.elim
    · rcases valid'_inl hv with c | ⟨w, hw, h₁, h₂, h₃, -⟩
      · exact (hC c).elim
      · exact said_counts R S hν hc hM ⟨hw, h₁, h₂⟩ h₃ (cl i)
    · rw [hv] at hτ
      obtain ⟨w, hw, hw'⟩ := S.statement he ⟨s₁, a₁, b₁⟩ hc' hC (.inl ⟨i, .inr rfl⟩) hτ
      exact said_counts R S hν hc hM hw hw' (cl i))
  refine ⟨rfl, .inr ⟨set_ne hx' fun e => ?_, _, _, q, fun ll => ?_⟩⟩
  · have := congrArg (fun w : Proc p π => w.seen.map (·.rest.length)) e
    simp [went, hs] at this
  have st := store_shape (place_shadow G H E x a bb cc).2 (P.map (· 0))
  have K := R.keep s₁.subset
    (d := (storeOf (place Γ H E x).1 (P.map (· 0))).toList.map fun k => (born T x b V (P.map (· 0)) k, k.2.2))
    (d' := (storeOf (place Γ H E { x with s1 := a, mine := bb, points := cc }).1 (P.map (· 0))).toList.map fun k =>
      (born T x b V (P.map (· 0)) k, k.2.2))
    (dL := (storeOf (Late.place Γ H E v.2 y).1 (P.map (· 0))).toList.map fun k => ⟨y.party, .born (T.hash (nameOf T b.sid VL.V (P.map (· 0)) k))
      (x.duty.who, none, Moving.counts x.duty.job) b.sid (T.hash (.next VL.V (.shown (P.map (· 0))))) k.1 k.2.1, k.2.2⟩) ?_ ?_
  · obtain ⟨y', hy', tw'⟩ := K.procs n x hx
    cases hy.symm.trans hy'
    refine K.advance hx hx' hy (List.Subset.refl _) rfl rfl rfl rfl (told_went hs _) (twins_went tw' (List.Subset.refl _) hs hys _ _ ll)
      (fun b' hb' W hW i hi hC => by cases hW; exact K.pads n x y hx hy b' hb' V hs i hi hC) fun W hW msg hm => ?_
    cases hW
    exact R.backed x hxm V hs msg (by simpa using hm)
  · generalize storeOf (place Γ H E x).1 _ = o at st
    generalize storeOf (place Γ H E _).1 _ = o' at st
    rcases o with _ | ⟨r, t, s⟩ <;> rcases o' with _ | ⟨r', t', s'⟩ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at st
    · rfl
    · cases st; rfl
  · rw [hpl, hVL, tw.party]
    cases storeOf (place Γ H E x).1 (P.map (· 0)) with
    | none => exact .nil
    | some k => exact .cons ⟨rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩ .nil
end Gyre.Records.Typed.Lifted
