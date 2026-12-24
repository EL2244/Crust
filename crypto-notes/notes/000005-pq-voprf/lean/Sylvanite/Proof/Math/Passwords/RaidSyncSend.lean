import Sylvanite.Proof.Math.Passwords.RaidSyncCall
import Sylvanite.Proof.Math.Passwords.HardenStrayLogic
/-! Without a clash, the service's reply is made of honest responses. -/
open ENNReal
namespace Sylvanite
theorem Comp.Along.run_seen {Q : Type} {R : Q → Type} {α σ τ : Type} {Tr : ∀ q, σ → R q → σ → Prop} {Φ : α → σ → Prop}
    {h : ∀ q, τ → PMF (R q × τ)} (π : τ → σ) (hh : ∀ q t, ∀ o ∈ (h q t).support, Tr q (π t) o.1 (π o.2))
    {c : Comp Q R α} {t} (hc : Along Tr Φ c (π t)) : ∀ o ∈ (c.run h t).support, Φ o.1 (π o.2) := by
  induction c generalizing t with
  | pure a => intro o ho; simp at ho; subst ho; exact hc
  | query q k ih =>
    intro o ho
    simp only [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih _ (hc _ _ (hh _ _ _ hx)) o ho
  | sample p k ih =>
    intro o ho
    simp only [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih _ (hc _ hx) o ho

namespace Pw.Raid.Sync
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par)
open Harden.Stray (Tri)
variable [Channel]

variable {O : Type} {ω : Fns O fun _ : ℕ => Block} {shape : Bytes → Option Shape} {rates : Rate × Rate}

variable (ω) in
/-- The calls of the service. -/
def TrL : ∀ q : Pw.Call ℕ St' (Key ℕ), Uc.Fn × Aux → q.Ans → Uc.Fn × Aux → Prop
  | .block b, s, r, t => Ext s t ∧ r = fH ω b ∧ Lg ω t.2 b
  | .oprf (.evaluate k tag req), s, r, t => Ext s t ∧ ∀ x ∈ r, ((k.2, tag, req), x) ∈ t.1.answers
  | _, s, _, t => Ext s t

theorem TrL.ext {q s r t} (h : TrL ω q s r t) : Ext s t := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact h.1 | exact h

theorem tri_ext {α} (c : Party ℕ St' (Key ℕ) α) (s) : Tri (TrL ω) c s (fun _ t => Ext s t) fun _ => True :=
  (Tri.inv (Ext s) (fun _ _ _ _ e h => h.trans e.ext) c (.refl s)).mono (fun _ _ e => e) fun _ _ => trivial

abbrev seenS (kref tag req : Bytes) : Bytes := frame "seen" [kref, tag, req]

/-- The response has the right length and is the server's, or there is a clash. -/
def Fits (t : Uc.Fn × Aux) (tag : Bytes) (i len : ℕ) (req r : Bytes) : Prop :=
  r.length = len ∧ (((i, tag, req), r) ∈ t.1.answers ∨ t.2.Clash)
theorem Fits.ext {s t g i n q r} (h : Fits s g i n q r) (x : Ext s t) : Fits t g i n q r :=
  ⟨h.1, h.2.imp (x.answers ·) x.clash⟩

theorem answers_tri {seen kref tag i len} (reqs : List Bytes) {s : Uc.Fn × Aux} (hi : s.1.owner kref = some i)
    (hl : ∀ q ∈ reqs, Lg ω s.2 (seenS kref tag q)) (hs : ∀ id r, seen id = some r → Entered ω s (id, r)) :
    Tri (TrL ω) (answers seen tag (reqs.map fun q => ((kref, i), q, hashF (fH ω) num(digestBytes) "seen" [kref, tag, q], len))) s
      (fun o t => Ext s t ∧ (∀ e ∈ o.2, Entered ω t e) ∧
        ∀ b ∈ o.1, ∃ rs, b = rs.flatten ∧ List.Forall₂ (Fits t tag i len) reqs rs) fun _ => True := by
  induction reqs generalizing s with
  | nil => exact .pure' ⟨.refl _, by simp, by simp⟩
  | cons q qs ih =>
    simp only [List.map_cons, answers]
    have hl' := fun q m => hl q (.tail _ m)
    split
    · rename_i r e
      obtain ⟨e, l⟩ := Option.filter_eq_some_iff.1 e
      refine (ih hi hl' hs).map fun o t h => ⟨h.1, h.2.1, fun b hb => ?_⟩
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨rs, rfl, h'⟩ := h.2.2 b hb'
      refine ⟨r :: rs, rfl, .cons (Fits.ext ⟨by simpa using l, ?_⟩ h.1) h'⟩
      obtain ⟨k, g, p, j, a, x, y, z⟩ := hs _ _ e
      by_cases c : seenS kref tag q = seenS k g p
      · have := frame_same.1 c
        simp only [List.cons.injEq, and_true] at this
        obtain ⟨rfl, rfl, rfl⟩ := this
        cases hi.symm.trans a; exact .inl x
      · exact .inr ((hl q (.head _)).clash z c y)
    · refine (Tri.call _).bind fun r t ⟨x, e⟩ => ?_
      rcases r with _ | r
      · exact .pure' ⟨x, by simp, by simp⟩
      have en : Entered ω t (hashF (fH ω) num(digestBytes) "seen" [kref, tag, q], r) :=
        ⟨kref, tag, q, i, x.owner hi, e r rfl, rfl, x.hlog (hl q (.head _))⟩
      dsimp only
      split_ifs with l
      · exact .pure' ⟨x, by simpa using en, by simp⟩
      refine (ih (x.owner hi) (fun q m => x.hlog (hl' q m)) fun id r e => (hs id r e).ext x).map
        fun o u h => ⟨x.trans h.1, by simpa using ⟨en.ext h.1, fun a b => h.2.1 (a, b)⟩, fun b hb => ?_⟩
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨rs, rfl, h'⟩ := h.2.2 b hb'
      exact ⟨r :: rs, rfl, .cons (Fits.ext ⟨by simpa using l, .inl (e r rfl)⟩ h.1) h'⟩

theorem work_tri {keys : List (Key (Key ℕ))} {kref tg} (reqs : List Bytes) (s : Uc.Fn × Aux) :
    Tri (TrL ω) ((reqs.map (kref, ·)).mapM fun a => (do
        let sk ← need .unknownKey (keys.lookup a.1)
        let s ← need .unknownKey (shape a.1)
        check .malformed (s.minReq ≤ a.2.length ∧ a.2.length ≤ s.maxReq)
        pure (sk, a.2, ← hash num(digestBytes) "seen" [a.1, tg, a.2], s.resp) : Party ℕ St' (Key ℕ) _)) s
      (fun w t => Ext s t ∧ (∀ q ∈ reqs, Lg ω t.2 (seenS kref tg q)) ∧
        (reqs ≠ [] → (keys.lookup kref).isSome ∧ (shape kref).isSome) ∧ ∀ k sh, keys.lookup kref = some k →
          shape kref = some sh → w = reqs.map fun q => (k, q, hashF (fH ω) num(digestBytes) "seen" [kref, tg, q], sh.resp))
      fun _ => True := by
  induction reqs generalizing s with
  | nil => exact .pure' ⟨.refl _, by simp, by simp, by simp⟩
  | cons q qs ih =>
    rw [List.map_cons, List.mapM_cons]
    refine Tri.bind (P := fun w t => Ext s t ∧ Lg ω t.2 (seenS kref tg q) ∧ ∃ k sh, keys.lookup kref = some k ∧
      shape kref = some sh ∧ w = (k, q, hashF (fH ω) num(digestBytes) "seen" [kref, tg, q], sh.resp)) ?_ ?_
    · refine (Tri.need _ fun _ => trivial).step fun k ek => (Tri.need _ fun _ => trivial).step fun sh es =>
        (Tri.check _ fun _ => trivial).step fun _ _ => Tri.bind (P := fun a t => Ext s t ∧
          a = hashF (fH ω) num(digestBytes) "seen" [kref, tg, q] ∧ Lg ω t.2 (seenS kref tg q))
          ((Tri.call _).map fun _ _ e => ⟨e.1, by rw [e.2.1]; rfl, e.2.2⟩)
          fun _ _ e => .pure' ⟨e.1, e.2.2, k, sh, ek, es, by rw [e.2.1]⟩
    · rintro _ t ⟨x, l, k, sh, ek, es, rfl⟩
      refine (ih t).bind fun w u ⟨y, a, _, c⟩ => .pure' ⟨x.trans y, List.forall_mem_cons.2 ⟨y.hlog l, a⟩,
        fun _ => by simp [ek, es], fun k' sh' ek' es' => ?_⟩
      cases ek.symm.trans ek'; cases es.symm.trans es'
      rw [c _ _ ek es]; rfl

theorem serve_tri {keys seen tenant msg now full q} {s : Uc.Fn × Aux}
    (hk : ∀ k ∈ keys, k.2.1 = k.1 ∧ s.1.owner k.1 = some k.2.2) (hs : ∀ id r, seen id = some r → Entered ω s (id, r)) :
    Tri (TrL ω) (Harden.serve shape keys seen rates tenant msg now full q) s
      (fun o t => (∀ e ∈ o.2.1, Entered ω t e) ∧ ∀ b ∈ o.1, t.2.Clash ∨ Honest shape t.1 tenant msg b) fun _ => True := by
  refine (Tri.lift _ fun _ => trivial).step fun ⟨h, kref, reqs⟩ e₀ => (Tri.lift _ fun _ => trivial).step fun tg e₁ => ?_
  have ne : reqs ≠ [] := by
    simp only [Parser.all_eq_ok, Harden.readMsg, Parser.bind_eq_ok, requests_eq_ok, Parser.pure_apply, Except.ok.injEq,
      Prod.mk.injEq] at e₀
    obtain ⟨_, _, -, _, _, -, _, _, e, ⟨-, -, rfl⟩, -⟩ := e₀
    rintro rfl; simp at e
  unfold evaluate
  refine (work_tri reqs s).bind fun w t ⟨x, hl, ex, hw⟩ => ?_
  obtain ⟨⟨k, i⟩, ek⟩ := Option.isSome_iff_exists.1 (ex ne).1
  obtain ⟨sh, es⟩ := Option.isSome_iff_exists.1 (ex ne).2
  have m : (kref, k, i) ∈ keys := by obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 ek; simp
  obtain ⟨rfl, hi⟩ : k = kref ∧ s.1.owner kref = some i := hk _ m
  rw [hw _ _ ek es]
  have z : ∀ u, Ext t u → Tri (TrL ω)
      (answers seen tg (reqs.map fun q => ((k, i), q, hashF (fH ω) num(digestBytes) "seen" [k, tg, q], sh.resp)) >>= fun o =>
        if o.2 = [] then pure (o.1, o.2, q) else spend rates tg now full o.2.length true q >>= fun b => pure (o.1, o.2, b)) u
      (fun o t => (∀ e ∈ o.2.1, Entered ω t e) ∧ ∀ b ∈ o.1, t.2.Clash ∨ Honest shape t.1 tenant msg b) fun _ => True :=
    fun u y => (answers_tri reqs ((x.trans y).owner hi) (fun q m => y.hlog (hl q m))
      fun id r e => (hs id r e).ext (x.trans y)).bind fun o v ⟨a, b, c⟩ => by
      have fin : ∀ v', Ext v v' → (∀ e ∈ o.2, Entered ω v' e) ∧
          ∀ b ∈ o.1, v'.2.Clash ∨ Honest shape v'.1 tenant msg b := fun v' g =>
        ⟨fun e m => (b e m).ext g, fun r hr => by
          by_cases cl : v'.2.Clash
          · exact .inl cl
          obtain ⟨rs, rfl, d⟩ := c r hr
          refine .inr fun _ _ _ _ _ a₀ a₁ a₂ => ?_
          cases e₀.symm.trans a₀; cases e₁.symm.trans a₁; cases es.symm.trans a₂
          exact ⟨i, rs, (((x.trans y).trans a).trans g).owner hi, rfl,
            d.imp fun _ _ f => ⟨f.1, (f.ext g).2.resolve_right cl⟩⟩⟩
      split_ifs
      exacts [.pure' (fin _ (.refl _)), (tri_ext _ _).bind fun _ _ g => .pure' (fin _ g)]
  simp only [pure_bind]
  split_ifs
  · exact (tri_ext _ _).bind fun _ u g => z u g
  · exact z _ (.refl _)

variable [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par}

theorem eval_answers (sym i tag req s) : (tcall ef ob blank hard S X ver π sym (.oprf (.evaluate i tag req)) s).All
    fun o => ∀ x ∈ o.1, ((i, tag, req), x) ∈ o.2.2.2.1.answers := by
  obtain ⟨l, t, f, a⟩ := s
  simp only [tcall]
  split_ifs
  · exact .pure _ (by simp)
  · refine (All.triv _).bind fun o _ => ?_
    split_ifs
    · exact .pure _ (by simp)
    · exact (All.triv _).bind fun o _ => .pure _ (by rintro _ ⟨⟩; exact .head _)

theorem logged_tr (q) (t : List Harden.Ask × St2 ef ob blank X) :
    ∀ o ∈ (compose logged (pc ef ob blank hard S X ver π ω false) q t).support, TrL ω q t.2.1.2.2 o.1 o.2.2.1.2.2 := by
  intro o ho
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  have x := run_ext _ _ _ a ha
  rcases q with b | _ | _ | _ | _ | ⟨k, tag, req⟩ | _ | _ | _
  case block =>
    obtain ⟨m, ⟨l, u, f, c⟩, w⟩ := t
    simp only [logged, run_map, run_ask, pc, compose, tcall, run_blk, PMF.pure_map, PMF.mem_support_pure_iff] at ha
    subst ha
    exact ⟨x, rfl, .head _⟩
  case evaluate =>
    simp only [logged, run_map, run_ask] at ha
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    exact ⟨x, (eval_answers ..).run _ _ c hc⟩
  all_goals exact x

theorem send_left (s : Site ℕ St' ℕ) (tenant msg n) (t : St2 ef ob blank X)
    (hk : ∀ k ∈ s.secrets, t.1.2.2.1.owner k.1 = some k.2) (hc : ∀ e ∈ s.cache, Entered ω t.1.2.2 e) :
    ∀ o ∈ ((s.send shape rates tenant msg n).run (pc ef ob blank hard S X ver π ω false) t).support,
      o.2.1.2.2.2.Clash ∨ ((∀ e ∈ o.1.2.cache, Entered ω o.2.1.2.2 e) ∧
        ∀ resp, o.1.1 = .ok resp → Honest shape o.2.1.2.2.1 tenant msg resp) := by
  intro o ho
  have x := run_ext _ _ _ o ho
  simp only [Site.send, run_bind, run_sim, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
  obtain ⟨_, ⟨⟨r, l, u⟩, hr, rfl⟩, ho⟩ := ho
  have := Along.run_seen (fun t : List Harden.Ask × St2 ef ob blank X => t.2.1.2.2) logged_tr (t := (s.asked, t))
    (serve_tri (ω := ω) (fun k m => ?_) fun id r e => ?_).run _ hr
  · erw [run_pure] at ho
    rw [PMF.mem_support_pure_iff] at ho
    subst ho
    rcases r with _ | ⟨out, fresh, q⟩
    · exact .inr ⟨fun e m => (hc e m).ext x, nofun⟩
    · by_cases cl : u.1.2.2.2.Clash
      · exact .inl cl
      refine .inr ⟨fun e m => (List.mem_append.1 m).elim (this.1 e) fun m => (hc e m).ext x, fun resp e => ?_⟩
      cases out with
      | none => cases e
      | some b => cases e; exact (this.2 _ rfl).resolve_left cl
  · obtain ⟨k, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨_, -, e⟩ := List.mem_filterMap.1 m'
    exact ⟨rfl, hk k (List.mem_of_getElem? e)⟩
  · split_ifs at e
    obtain ⟨_, _, e', -⟩ := List.lookup_eq_some_iff.1 e
    exact hc _ (by rw [e']; simp)

end Pw.Raid.Sync
end Sylvanite
