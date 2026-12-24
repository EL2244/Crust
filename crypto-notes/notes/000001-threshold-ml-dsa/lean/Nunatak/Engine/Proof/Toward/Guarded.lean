import Nunatak.Engine.Proof.Toward.SignerBox
import Nunatak.Engine.Proof.Toward.RunInv
import Nunatak.Engine.Proof.Toward.Via
/-! # Calls of the box are in order on live runs: one run

`Wp D Post p u` follows the program `p` from the state `u` of the host below it and the records of the box. Along each path, every
call of the box is in order and the result meets `Post`, until a point after which every result is dead (`D`). Then the guard of
the box changes the mass of no result that is not dead. This file proves the rules of `Wp`, and applies them to the steps of an
honest signer that faces a corrupt signer and to the dealer's first answer. -/
noncomputable section
namespace Nunatak.Engine.Toward
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine.Hosts Inputs
open scoped ENNReal

section Wp
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {Q τ : Type} {R : Q → Type} (own : Request → Sid → Signer → Tabs) (g₀ : (y : Q) → τ → PMF (R y × τ))
/-- Along each path of the program, every call of the box is in order and the result meets `Post`, until a point after which
every result meets `D`. -/
inductive Wp {α : Type} (D : α → Prop) (Post : α → τ × Ghost F → Prop) :
    Prog (Q ⊕ BoxCall F) (Two R BoxCall.Reply) α → τ × Ghost F → Prop
  | ret {a u} : Post a u → Wp D Post (.ret a) u
  | draw {β : Type} {l : PMF β} {k u} : (∀ b, Wp D Post (k b) u) → Wp D Post (.draw l k) u
  | ora {y : Q} {k : R y → _} {u : τ × Ghost F} : (∀ r ∈ (g₀ y u.1).support, Wp D Post (k r.1) (r.2, u.2)) →
      Wp D Post (.ask (.inl y) k) u
  | box {b : BoxCall F} {k : b.Reply → _} {u : τ × Ghost F} : Guard own u.2 b → (∀ y, Wp D Post (k y) (u.1, upd u.2 b y)) →
      Wp D Post (.ask (.inr b) k) u
  | dead {p u} : Leaves D p → Wp D Post p u
variable {own g₀} {α β : Type} {D : α → Prop} {Post : α → τ × Ghost F → Prop}
  {p : Prog (Q ⊕ BoxCall F) (Two R BoxCall.Reply) α} {u : τ × Ghost F}
namespace Wp
/-- The guard changes the mass of no result that is not dead. -/
theorem law (h : Wp own g₀ D Post p u) (κ : Ker F) (r : α × τ × Ghost F) (hr : ¬ D r.1) :
    lawWith (low own g₀ fun _ => κ) p u r = lawWith (low own g₀ (guarded own κ)) p u r := by
  induction h with
  | ret _ => rfl
  | draw _ ih => simp only [lawWith, PMF.bind_apply, ih]
  | @ora y k u _ ih =>
    simp only [lawWith, low, PMF.bind_map, PMF.bind_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ (g₀ y u.1).support
    · exact congrArg _ (ih x hx)
    · rw [PMF.mem_support_iff, not_not] at hx; rw [hx, zero_mul, zero_mul]
  | @box b k u hb _ ih =>
    simp only [lawWith, low, guarded, note, if_pos hb, PMF.bind_map, PMF.bind_apply]
    exact tsum_congr fun x => congrArg _ (ih x)
  | @dead p u hp =>
    have z (κ' : Ghost F → Ker F) := mt (lawWith_leaves (h := low own g₀ κ') hp u r) hr
    simp only [PMF.mem_support_iff, not_not] at z
    rw [z, z]
/-- Each result that is not dead meets `Post`, however the box answers. -/
theorem post (h : Wp own g₀ D Post p u) (κ : Ghost F → Ker F) :
    ∀ r ∈ (lawWith (low own g₀ κ) p u).support, ¬ D r.1 → Post r.1 r.2 := by
  induction h with
  | ret h => intro r hr _; obtain rfl := mem_lawWith_pure.1 hr; exact h
  | draw _ ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b r hb
  | ora _ ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ih x hx r hb
  | box hg _ ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    simp only [note, if_pos hg] at hb
    exact ih x r hb
  | dead hp => intro r hr hd; exact absurd (lawWith_leaves hp _ r hr) hd
theorem bind {D' : β → Prop} {Post' : β → τ × Ghost F → Prop} {k : α → Prog (Q ⊕ BoxCall F) (Two R BoxCall.Reply) β}
    (h : Wp own g₀ D Post p u) (hk : ∀ a u', Post a u' → Wp own g₀ D' Post' (k a) u') (hd : ∀ a, D a → Leaves D' (k a)) :
    Wp own g₀ D' Post' (p >>= k) u := by
  induction h with
  | ret h => exact hk _ _ h
  | draw _ ih => exact .draw ih
  | ora _ ih => exact .ora ih
  | box hg _ ih => exact .box hg ih
  | dead hp => exact .dead (leaves_bind_of hp hd)
theorem seq {D' : β → Prop} {Post' : β → τ × Ghost F → Prop} {k : α → Prog (Q ⊕ BoxCall F) (Two R BoxCall.Reply) β}
    (h : Wp own g₀ (fun _ => False) Post p u) (hk : ∀ a u', Post a u' → Wp own g₀ D' Post' (k a) u') :
    Wp own g₀ D' Post' (p >>= k) u := h.bind hk fun _ h => h.elim
theorem map {D' : β → Prop} {Post' : β → τ × Ghost F → Prop} (f : α → β)
    (h : Wp own g₀ (fun a => D' (f a)) (fun a => Post' (f a)) p u) : Wp own g₀ D' Post' (f <$> p) u :=
  h.bind (fun _ _ h => .ret h) fun _ h => h
theorem mono {Post' : α → τ × Ghost F → Prop} (h : Wp own g₀ D Post p u) (hp : ∀ a u, Post a u → Post' a u) :
    Wp own g₀ D Post' p u := by
  rw [← bind_pure p]; exact h.bind (fun _ _ h => .ret (hp _ _ h)) fun _ h => h
theorem sample {l : PMF β} {k : β → Prog (Q ⊕ BoxCall F) (Two R BoxCall.Reply) α} (h : ∀ b, Wp own g₀ D Post (k b) u) :
    Wp own g₀ D Post (sample l >>= k) u := .draw h
end Wp
end Wp

section Run
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {σ τ : Type}
/-- The calls of the world and the engine's oracles, and those of the box. -/
abbrev QB (W : World) (F : Field₂) (M : EtaMac) := (W.Q ⊕ Call F M) ⊕ BoxCall F
/-- Their answers. -/
abbrev RB (W : World) (F : Field₂) (M : EtaMac) : QB W F M → Type := Two (Two W.R (Call.Reply F M)) BoxCall.Reply
/-- A call of the world or the engine's oracles, beside the box. -/
def up (y : W.Q ⊕ Call F M) : Prog (QB W F M) (RB W F M) (Two W.R (Call.Reply F M) y) := call (R := RB W F M) (Sum.inl y)
/-- The plug-ins with the honest signer's proof asked of the box. -/
def boxed (X : Plug F M (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ) : Plug F M (QB W F M) (RB W F M) σ :=
  { X.via up with
    pair := fun rq sd me w pts => call (R := RB W F M) (Sum.inr (.pair rq sd me w pts))
    level := fun rq sd me a => call (R := RB W F M) (Sum.inr (.level rq sd me a)) }
/-- The weights as a sequence. -/
def wt (w : Weights F) : ℕ → F.E := fun j => if h : j < relCap then w ⟨j, h⟩ else 0

variable (own : Request → Sid → Signer → Tabs) (g₀ : (y : W.Q ⊕ Call F M) → τ → PMF (Two W.R (Call.Reply F M) y × τ))
  (Wt : τ → F.E → Weights F → Prop)
/-- The host keeps the weights that it gave: `Wt t s w` says that it gave `w` on the seed `s`. -/
structure Tracks : Prop where
  mono : ∀ y t, ∀ r ∈ (g₀ y t).support, ∀ s w, Wt t s w → Wt r.2 s w
  call : ∀ s t, ∀ r ∈ (g₀ (.inr (.weights s)) t).support, Wt r.2 s r.1 ∧ ∀ w, Wt t s w → r.1 = w
/-- The state `t'` holds the weights that `t` holds. -/
def Ext (t t' : τ) : Prop := ∀ s w, Wt t s w → Wt t' s w
/-- The record of a name agrees with the stored values, the coins `cs` of the seed and the weights that the host gave. -/
structure Base (ρ : Rec F) (rq : Request) (me : Signer) (S : Stored F M) (cs : Coins F) (t : τ) : Prop where
  rq_eq : ρ.rq = rq
  me_eq : ρ.me = me
  pair : ρ.pair = S.pair
  pts : ρ.pts = points cs
  w : ∃ w, Wt t cs.1 w ∧ ρ.w = wt w
/-- The record of a name agrees with the exchange of its honest signer: the levels sent, and once a level is sent, the tables and
the pad of the second verifier. -/
def Link (I : Inputs F M) (st : RunState F M) (ρ : Rec F) : Prop :=
  st.mine.filterMap (·.level) = ρ.sent ∧ (ρ.sent ≠ [] → ρ.v = I.secondTables st I.me ∧ ρ.pv = (I.seedC I.sid).proof I.me 0)
/-- The plug-ins give the halves of the signer with inputs `J` and part `P`, and with all of them sent its relations hold. -/
structure Paired (X : Plug F M (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ) (I J : Inputs F M) (P : Part F M) : Prop where
  half : ∀ m t o, X.half I.rq I.sid I.me I.gOld m t o = pure (J.myHalf P (Laws.runState m t) o)
  holds : ∀ st : RunState F M, (halvesOf st true).length = I.total → TrueHalves J P (halvesOf st true) (halvesOf st false) →
    Facts.HoldsOn (own I.rq I.sid I.me) (I.secondTables st I.me)
  shape : ∀ st : RunState F M, (I.secondTables st I.me).1 = (own I.rq I.sid I.me).1

variable {own g₀ Wt} (hT : Tracks g₀ Wt) {α : Type} {D : α → Prop} {Post : α → τ × Ghost F → Prop}
theorem Ext.refl (t : τ) : Ext Wt t t := fun _ _ h => h
theorem Ext.trans {t t' t'' : τ} (h : Ext Wt t t') (h' : Ext Wt t' t'') : Ext Wt t t'' := fun s w x => h' s w (h s w x)
theorem Base.mono {ρ : Rec F} {rq me} {S : Stored F M} {cs} {t t' : τ} (h : Base Wt ρ rq me S cs t) (e : Ext Wt t t') :
    Base Wt ρ rq me S cs t' := ⟨h.1, h.2, h.3, h.4, h.5.imp fun _ x => ⟨e _ _ x.1, x.2⟩⟩
include hT
/-- A program that does not call the box. -/
theorem wp_up {P : α → Prop} {p : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) α} (hp : Leaves P p) (t : τ) (g : Ghost F)
    (h : ∀ a t', P a → Ext Wt t t' → Post a (t', g)) : Wp own g₀ D Post (p.via up) (t, g) := by
  induction p generalizing t with
  | ret a => exact .ret (h a t hp (Ext.refl t))
  | draw l k ih => exact .draw fun b => ih b (hp b) t h
  | ask y k ih => exact .ora fun r hr => ih r.1 (hp r.1) r.2 fun a t' ha e => h a t' ha (Ext.trans (hT.mono y t r hr) e)
theorem wp_up' (p : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) α) (t : τ) (g : Ghost F) :
    Wp own g₀ D (fun _ u => Ext Wt t u.1 ∧ u.2 = g) (p.via up) (t, g) :=
  wp_up hT (leaves_true (fun _ => trivial) p) t g fun _ _ _ e => ⟨e, rfl⟩
variable {X : Plug F M (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) σ}
  (hora : ∀ y, X.ora y = call (R := Two W.R (Call.Reply F M)) (Sum.inr y))
theorem wp_up₂ {P : α → Prop} {p : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) α} (hp : Leaves P p) (t : τ) (g : Ghost F) :
    Wp own g₀ D (fun a u => P a ∧ Ext Wt t u.1 ∧ u.2 = g) (p.via up) (t, g) :=
  wp_up hT hp t g fun _ _ h e => ⟨h, e, rfl⟩
theorem wp_ora (y : Call F M) (t : τ) (g : Ghost F) :
    Wp own g₀ (fun _ => False) (fun _ u => Ext Wt t u.1 ∧ u.2 = g) ((boxed X).ora y) (t, g) := wp_up' hT (X.ora y) t g
theorem wp_view (rq : Request) (sd : Sid) (i : Signer) (key : ModPair) (t : τ) (g : Ghost F) :
    Wp own g₀ (fun _ => False) (fun _ u => Ext Wt t u.1 ∧ u.2 = g) ((boxed X).view rq sd i key) (t, g) :=
  wp_up' hT (X.view rq sd i key) t g
omit hT in
theorem wp_pair {rq sd me w pts} {k : FinalPair F → Prog (QB W F M) (RB W F M) α} {t : τ} {g : Ghost F}
    (hG : Guard own g (.pair rq sd me w pts))
    (h : ∀ y, Wp own g₀ D Post (k y) (t, update g sd (some ⟨rq, me, w, pts, y, ([], 0, 0), 0, []⟩))) :
    Wp own g₀ D Post ((boxed X).pair rq sd me w pts >>= k) (t, g) := .box hG h
omit hT in
theorem wp_level {rq sd me} {a : LevelArgs F} {k : LevelVals F → Prog (QB W F M) (RB W F M) α} {t : τ} {g : Ghost F} {ρ : Rec F}
    (hg : g sd = some ρ) (hG : LevelOk own ρ rq sd me a)
    (h : ∀ y, Wp own g₀ D Post (k y) (t, update g sd (some ⟨rq, me, a.w, a.seedPts, a.pair, a.v, a.pv, a.sent ++ [y]⟩))) :
    Wp own g₀ D Post ((boxed X).level rq sd me a >>= k) (t, g) := .box ⟨ρ, hg, hG⟩ h
omit hT in
theorem boxed_withEnd (I : Inputs F M) (S : Stored F M) (st : RunState F M) (b : Body F) :
    (boxed X).withEnd I S st b = (X.withEnd I S st b).via up := by
  unfold Plug.withEnd
  simp only [via_ite, via_bind, via_pure]
  rfl
omit hT in
theorem boxed_run {α : Type} (p : Ask F M α) : (boxed X).run p = (X.run p).via up := (Plug.run_via up X p).symm
include hora
/-- A call of the weights gives the weights that the host gave before on the seed, and the host keeps them. -/
theorem wp_weights (s : F.E) (t : τ) (g : Ghost F) : Wp own g₀ (fun _ => False)
    (fun w u => Ext Wt t u.1 ∧ u.2 = g ∧ ∃ w', w = wt w' ∧ Wt u.1 s w' ∧ ∀ w₀, Wt t s w₀ → w' = w₀)
    ((boxed X).run (weightsOf s)) (t, g) := by
  have e : (boxed X).run (weightsOf s) = .ask (Sum.inl (Sum.inr (.weights s))) fun w => .ret (wt w) := by
    rw [boxed_run, Plug.run, weightsOf, ask', via_bind, via_call, hora]; rfl
  rw [e]
  exact .ora fun r hr => .ret ⟨hT.mono _ t r hr, rfl, r.1, rfl, (hT.call s t r hr).1, (hT.call s t r hr).2⟩

variable (hC : Facts.Causal) {I J : Inputs F M} {P : Part F M} (hp : Paired own X I J P) {S : Stored F M} {cs : Coins F}
  {st : RunState F M} {t : τ} {g : Ghost F} {ρ : Rec F}
include hC hp
/-- The next body of an honest signer calls the box in order. -/
theorem wp_nextBody (hg : g I.sid = some ρ) (hb : Base Wt ρ I.rq I.me S cs t) (hl : Link I st ρ) (hn : Counts I.total st)
    (hh : TrueHalves J P (halvesOf st true) (halvesOf st false)) (hc : sendsLevel st → TrueCoins cs st) :
    Wp own g₀ (fun _ => False) (fun out u => Ext Wt t u.1 ∧ ∃ ρ', u.2 = update g I.sid (some ρ') ∧ Base Wt ρ' I.rq I.me S cs u.1 ∧
      Link I { st with mine := st.mine ++ [out] } ρ' ∧ Counts I.total { st with mine := st.mine ++ [out] } ∧
      TrueHalves J P (halvesOf st true ++ out.halves) (halvesOf st false)) ((boxed X).nextBody I S cs st) (t, g) := by
  obtain ⟨hs, e, hlen, htrue⟩ := nextHalves_true (boxed X) I st hC J P (fun m t o => congrArg (Prog.via up) (hp.half m t o)) hh
  have hend := boxed_withEnd (X := X) I S st
  have hlen' := hlen
  rw [nextOpenings_eq, List.length_range'] at hlen'
  have same (b b' : Body F) (e : b.halves = b'.halves) : I.secondTables { st with mine := st.mine ++ [b] } I.me =
      I.secondTables { st with mine := st.mine ++ [b'] } I.me :=
    secondTables_halves hC I (by simp only [halves_mine_mine, e]) (by simp only [halves_mine_theirs])
  have old (h0 : ρ.sent ≠ []) (b : Body F) (e : b.halves = hs) :
      I.secondTables { st with mine := st.mine ++ [b] } I.me = I.secondTables st I.me := by
    have h1 := hn.sent (by rw [levelsOut, hl.1]; exact List.length_pos_of_ne_nil h0)
    have : hs = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact secondTables_halves hC I (by simp only [halves_mine_mine, e, this, List.append_nil]) (by simp only [halves_mine_theirs])
  unfold Plug.nextBody
  rw [e, pure_bind]
  unfold Plug.nextLevel
  by_cases hsl : sendsLevel st
  · rw [if_pos hsl, bind_assoc]
    have hc := hc hsl
    obtain ⟨h5, hk⟩ := hsl
    refine (wp_weights hT hora _ t g).seq ?_
    rintro w ⟨t', g'⟩ ⟨ext, rfl, w', rfl, -, hw⟩
    obtain ⟨w₀, hw₀, hρ⟩ := hb.w
    have c0 : ((coinsIn st).getD 0 (0, 0)).1 = cs.1 := hc 0 (by omega)
    rw [c0] at hw
    obtain rfl := hw w₀ hw₀
    have hi : levelsOut st = ρ.sent.length := by rw [levelsOut, hl.1]
    have full := hn.full (List.ne_nil_of_length_pos (by omega))
    rw [bind_map_left]
    have hv : (Plug.levelArgs I S cs st hs (wt w')).v =
      I.secondTables { st with mine := st.mine ++ [⟨none, hs, none, none, none⟩] } I.me := rfl
    refine wp_level hg ⟨hb.rq_eq, hb.me_eq, hρ.symm, hb.pts.symm, hb.pair.symm, hl.1, ?_, fun k hk' => ?_,
      fun h0 => ⟨hv.trans ((old h0 _ rfl).trans (hl.2 h0).1.symm), (hl.2 h0).2.symm⟩, hv ▸ hp.holds _ ?_ ?_,
      hv ▸ hp.shape _⟩ fun y => ?_
    · exact (Nat.mod_eq_of_lt h5).trans hi
    · have hk' : k.val < levelsOut st % 5 := hk'
      rw [Nat.mod_eq_of_lt h5] at hk'
      refine (hc (k.val + 1) (by omega)).trans ?_
      have : (k.val + 1) % 5 = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [shown, hb.pts, points, this, Fin.ext_iff, Fin.val_zero, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    · have := hn.le
      rw [halves_mine_mine, List.length_append]; dsimp only; omega
    · rw [halves_mine_mine]; exact htrue
    · rw [hend]
      refine wp_up hT (withEnd_leaves X I S st _) _ _ fun b t'' hb' ext' => ⟨ext.trans ext',
        ⟨I.rq, I.me, wt w', points cs, S.pair, (Plug.levelArgs I S cs st hs (wt w')).v, (I.seedC I.sid).proof I.me 0,
          st.mine.filterMap (·.level) ++ [y]⟩, by dsimp only [Plug.levelArgs],
        ⟨rfl, rfl, rfl, rfl, w', ext' _ _ (ext _ _ hw₀), rfl⟩, ⟨?_, fun _ => ⟨hv.trans (same _ _ hb'.2.1.symm), rfl⟩⟩,
        hn.send (hb'.2.1 ▸ hlen) (by rw [hb'.2.2.2]; exact ⟨fun _ => ⟨h5, hk⟩, fun _ => rfl⟩), hb'.2.1 ▸ htrue⟩
      rw [levels_mine, hb'.2.2.2]; rfl
  · rw [if_neg hsl, pure_bind, hend]
    refine wp_up hT (withEnd_leaves X I S st _) _ _ fun b t' hb' ext => ⟨ext, ρ, by rw [← hg, update_eq_self], hb.mono ext,
      ⟨?_, fun h0 => ⟨(hl.2 h0).1.trans (old h0 _ hb'.2.1).symm, (hl.2 h0).2⟩⟩,
      hn.send (hb'.2.1 ▸ hlen) (by rw [hb'.2.2.2]; exact ⟨fun e => by simp at e, fun e => absurd e hsl⟩), hb'.2.1 ▸ htrue⟩
    rw [levels_mine, hb'.2.2.2, hl.1]; simp

/-- The history of an exchange: the counts, and true halves and coins. -/
structure Hist (I J : Inputs F M) (P : Part F M) (cs : Coins F) (st : RunState F M) : Prop where
  counts : Counts I.total st
  halves : TrueHalves J P (halvesOf st true) (halvesOf st false)
  coins : TrueCoins cs st
/-- An honest signer that takes a body calls the box in order, unless it answers a body with a false coin. -/
theorem wp_take (hg : g I.sid = some ρ) (hb : Base Wt ρ I.rq I.me S cs t) (hl : Link I st ρ) (hh : Hist I J P cs st) (b : Body F) :
    Wp own g₀ (fun r => r.1.isSome ∧ ¬ ∀ x ∈ b.coin, x.1 = shown cs ⟨(coinsIn st).length % 5, Nat.mod_lt _ (by norm_num)⟩)
      (fun r u => Ext Wt t u.1 ∧ ∃ ρ', u.2 = update g I.sid (some ρ') ∧ Base Wt ρ' I.rq I.me S cs u.1 ∧
        (r.2.failed = false → Link I r.2 ρ' ∧ Hist I J P cs r.2)) ((boxed X).take I S cs st b) (t, g) := by
  have hu : g = update g I.sid (some ρ) := by rw [← hg, update_eq_self]
  unfold Plug.take
  rw [boxed_run]
  have hacc : Leaves _ (X.run (I.acceptsWith (S.part I.me) st S.gs S.first b)) :=
    leaves_via (acceptsWith_leaves I (S.part I.me) st S.gs S.first b) _
  refine (wp_up₂ hT hacc t g).seq ?_
  rintro ok ⟨t', g'⟩ ⟨hok, ext, rfl⟩
  split_ifs with h
  swap
  · exact .ret ⟨ext, ρ, hu, hb.mono ext, fun e => by simp at e⟩
  obtain ⟨a₁, a₂⟩ := hok h
  have hn := hh.counts.take a₁ a₂
  have ht : TrueHalves J P (halvesOf { st with theirs := st.theirs ++ [b] } true)
      (halvesOf { st with theirs := st.theirs ++ [b] } false) := by
    rw [halves_theirs_theirs]; exact hh.halves.more hC hh.counts.step _
  have hl' : Link I { st with theirs := st.theirs ++ [b] } ρ := ⟨hl.1, fun h0 => ⟨(hl.2 h0).1.trans ?_, (hl.2 h0).2⟩⟩
  swap
  · have h1 : 0 < levelsOut st := by rw [levelsOut, hl.1]; exact List.length_pos_of_ne_nil h0
    have h2 := hh.counts.full (List.ne_nil_of_length_pos (h1.trans_le hh.counts.levels))
    have : b.halves = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact secondTables_halves hC I (by simp only [halves_theirs_mine]) (by simp only [halves_theirs_theirs, this, List.append_nil])
  dsimp only
  by_cases tc : ∀ x ∈ b.coin, x.1 = shown cs ⟨(coinsIn st).length % 5, Nat.mod_lt _ (by norm_num)⟩
  · have hc := hh.coins.take tc
    split_ifs
    · exact .ret ⟨ext, ρ, hu, hb.mono ext, fun _ => ⟨hl', hn, ht, hc⟩⟩
    · refine (wp_nextBody hT hora hC hp hg (hb.mono ext) hl' hn ht fun _ => hc).seq ?_
      rintro out ⟨t'', g''⟩ ⟨ext', ρ', e, b₁, b₂, b₃, b₄⟩
      split_ifs
      · exact .ret ⟨ext.trans ext', ρ', e, b₁, fun e => by simp at e⟩
      · exact .ret ⟨ext.trans ext', ρ', e, b₁, fun _ => ⟨b₂, b₃, (halves_mine_mine { st with theirs := st.theirs ++ [b] } out).symm ▸ b₄, hc⟩⟩
  · split_ifs
    · exact .dead (leaves_pure ⟨rfl, tc⟩)
    · by_cases hsl : sendsLevel { st with theirs := st.theirs ++ [b] }
      · refine .dead (leaves_bind_of (nextBody_leaves _ I S cs _) fun out ho => ?_)
        rw [if_neg fun e => by have := ho.2.2 hsl; rw [e.1] at this; simp at this]
        exact leaves_pure ⟨rfl, tc⟩
      · refine (wp_nextBody hT hora hC hp hg (hb.mono ext) hl' hn ht fun e => absurd e hsl).seq ?_
        rintro out ⟨t'', g''⟩ ⟨ext', ρ', e, b₁, -⟩
        split_ifs
        · exact .ret ⟨ext.trans ext', ρ', e, b₁, fun e => by simp at e⟩
        · exact .dead (leaves_pure ⟨rfl, tc⟩)

omit hC hp in
/-- The dealer's first answer calls the box in order. -/
theorem wp_dealFirst (A : Mat) (c : Corruption) (pc : Party → ModPair) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M)
    (hg : g sd = none) (hm : ∀ me, (own rq sd me).1.sum ≤ Facts.maxSlots) :
    Wp own g₀ (fun _ => False) (fun S u => Ext Wt t u.1 ∧ S.rq = rq ∧ ((BothHonest c rq.plan.roles ∧ u.2 = g) ∨
      ∃ me ρ, c.At rq.plan.roles (roleOf (1 - me)) ∧ u.2 = update g sd (some ρ) ∧
        Base Wt ρ rq me S ((seed (pieceOf (1 - me)) sd).coins me) u.1 ∧ ρ.sent = []))
      ((boxed X).dealFirst A c pc rq sd seed) (t, g) := by
  have hpt (cs : Coins F) (k) : ¬ Check.IsNode (Check.Field.nodes F) (points cs k) := Facts.sizes.2.2.2.2.2.1 F (cs.2 k)
  unfold Plug.dealFirst
  split_ifs with c₁ c₂
  · unfold Plug.dealOne
    refine (wp_view hT rq sd 0 _ t g).seq ?_
    rintro vw ⟨t₁, g'⟩ ⟨e₁, rfl⟩
    rw [boxed_run]
    refine (wp_up' hT _ t₁ g').seq ?_
    rintro pf ⟨t₂, g⟩ ⟨e₂, rfl⟩
    refine (wp_weights hT hora _ t₂ g).seq ?_
    rintro w₁ ⟨t₃, g'⟩ ⟨e₃, rfl, -⟩
    refine (wp_weights hT hora _ t₃ g').seq ?_
    rintro w₂ ⟨t₄, g⟩ ⟨e₄, rfl, w, rfl, hw, -⟩
    dsimp only
    refine wp_pair ⟨hg, hm _, hpt _⟩ fun y => .sample fun two => ?_
    refine (wp_ora hT _ t₄ _).seq ?_
    rintro m₁ ⟨t₅, g'⟩ ⟨e₅, rfl⟩
    refine (wp_ora hT _ t₅ _).seq ?_
    rintro m₂ ⟨t₆, g'⟩ ⟨e₆, rfl⟩
    exact .ret ⟨e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆)))), rfl,
      .inr ⟨1, ⟨rq, 1, wt w, points ((seed 0 sd).coins 1), y, ([], 0, 0), 0, []⟩, c₁, by dsimp only, ⟨rfl, rfl, rfl, rfl, w, e₆ _ _ (e₅ _ _ hw), rfl⟩, rfl⟩⟩
  · unfold Plug.dealTwo
    refine (wp_view hT rq sd 1 _ t g).seq ?_
    rintro vw ⟨t₁, g'⟩ ⟨e₁, rfl⟩
    rw [boxed_run]
    refine (wp_up' hT _ t₁ g').seq ?_
    rintro pf ⟨t₂, g⟩ ⟨e₂, rfl⟩
    refine (wp_weights hT hora _ t₂ g).seq ?_
    rintro w₁ ⟨t₃, g'⟩ ⟨e₃, rfl, w, rfl, hw, -⟩
    refine (wp_weights hT hora _ t₃ g').seq ?_
    rintro w₂ ⟨t₄, g⟩ ⟨e₄, rfl, -⟩
    dsimp only
    refine wp_pair ⟨hg, hm _, hpt _⟩ fun y => .sample fun two => ?_
    refine (wp_ora hT _ t₄ _).seq ?_
    rintro m₁ ⟨t₅, g'⟩ ⟨e₅, rfl⟩
    refine (wp_ora hT _ t₅ _).seq ?_
    rintro m₂ ⟨t₆, g'⟩ ⟨e₆, rfl⟩
    exact .ret ⟨e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆)))), rfl,
      .inr ⟨0, ⟨rq, 0, wt w, points ((seed 1 sd).coins 0), y, ([], 0, 0), 0, []⟩, c₂, by dsimp only, ⟨rfl, rfl, rfl, rfl, w, e₆ _ _ (e₅ _ _ (e₄ _ _ hw)), rfl⟩, rfl⟩⟩
  · have e : (boxed X).dealNone A rq sd seed = (X.dealNone A rq sd seed).via up := by
      unfold Plug.dealNone
      simp only [via_bind, via_sample, via_pure, boxed_run]
      rfl
    rw [e]
    refine wp_up hT (P := fun S => S.rq = rq) ?_ t g fun S t' h e => ⟨e, h, .inl ⟨⟨c₁, c₂⟩, rfl⟩⟩
    unfold Plug.dealNone
    exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
      leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_pure rfl
end Run
end Nunatak.Engine.Toward
