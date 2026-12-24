import Refine.MoulinMajorityFull.Proof.ClaimKeepsFirst
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreFreshView
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreFreshWire
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordPoints
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull.OneName
open Classical Function Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Links
variable {G : Setup} {β γ : Type} {k : Kit G} {last : LayerOutput G β → State G → Box.X Bool} {X : Tables}
  {H H' : List Point} {ws ws' : Wires G} {d d' : Hosts G}

theorem Traced.keep {c : ℕ} {τ : Trace G} (u : Traced X H ws c τ) (s : H ⊆ H')
    (e : ∀ l, ws'.links[c]? = some l → l.isOpen = true → ws.links[c]? = some l) (b : Bool) :
    Traced X H' ws' c { τ with live := b } :=
  ⟨u.names.mono s, fun n => let ⟨cs, a, v, r⟩ := u.views n; ⟨cs, a, v.mono s, fun m h ⟨l, x, y⟩ => r m h ⟨l, e l x y, y⟩⟩,
    fun m l x y => u.link m l (e l x y) y⟩
theorem Named.calm (u : Named X H d ws) (s : H ⊆ H') (disk : d'.disk = d.disk) (len : d'.traces.length = d.traces.length)
    (tr : ∀ (c : ℕ) τ', d'.traces[c]? = some τ' → ∃ (τ : Trace G) (b : Bool), d.traces[c]? = some τ ∧ τ' = { τ with live := b }) (cl : Closes ws ws') :
    Named X H' d' ws' := by
  refine ⟨len.trans (u.len.trans cl.1.symm), fun c τ' e j => ?_, fun y m => (u.disk y (disk ▸ m)).mono s⟩
  obtain ⟨τ, b, e', rfl⟩ := tr c τ' e
  exact (u.traces c τ e' j).keep s (cl.2 c) b
theorem Named.same (u : Named X H d ws) (s : H ⊆ H') (disk : d'.disk = d.disk) (tr : d'.traces = d.traces) (cl : Closes ws ws') :
    Named X H' d' ws' := u.calm s disk (by rw [tr]) (fun _ τ e => ⟨τ, τ.live, tr ▸ e, rfl⟩) cl
theorem Named.snoc (u : Named X H d ws) (s : H ⊆ H') (disk : d'.disk = d.disk) {τ : Trace G} {l : Link G}
    (tr : d'.traces = d.traces ++ [τ]) (ln : ws'.links = ws.links ++ [l]) (new : τ.joins = true → Traced X H' ws' ws.links.length τ) :
    Named X H' d' ws' := by
  refine ⟨by rw [tr, ln]; simp [u.len], fun c τ' e j => ?_, fun y m => (u.disk y (disk ▸ m)).mono s⟩
  rw [tr] at e
  by_cases lt : c < d.traces.length
  · rw [List.getElem?_append_left lt] at e
    exact (u.traces c τ' e j).keep s (fun l' x _ => by rwa [ln, List.getElem?_append_left (u.len ▸ lt)] at x) τ'.live
  · have : c = d.traces.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
    subst this
    simp only [List.getElem?_concat_length, Option.some.injEq] at e
    subst e
    exact u.len ▸ new j

theorem lower_wire {x : ByteMove G} {b b' : Lower k last} {l l' : List Point} {y : x.Reply} (h : LowerAct k last X x (b, l) y (b', l')) :
    l ⊆ l' ∧ ∃ ch bb f, y = (wireAt k X ch x b.1.1 bb f).1 ∧ b'.1.1 = (wireAt k X ch x b.1.1 bb f).2.1.1 := by
  obtain ⟨ch, -, pts, hby, rfl⟩ := lowerAct_by k last X x b l y b' l' h
  have e := lowerBy_wireAt' k last X ch x b 0
  rw [hby] at e
  exact ⟨List.subset_append_left .., _, _, _, e.1, by have e' : b' = _ := e.2; rw [e']⟩
theorem lower_closes {x : ByteMove G} {b b' : Lower k last} {l l' : List Point} {y : x.Reply} (h : LowerAct k last X x (b, l) y (b', l'))
    (h1 : ∀ j d, x ≠ .start j d) (h2 : ∀ c a b, x ≠ .reply c a b) (h3 : ∀ c d, x ≠ .sign c d) : l ⊆ l' ∧ Closes b.1.1 b'.1.1 := by
  obtain ⟨s, ch, bb, f, -, e⟩ := lower_wire h
  exact ⟨s, e ▸ wire_closes k X ch _ bb f x h1 h2 h3⟩
variable {z : Lower k last × List Point}
theorem wp_hashed {P : Option Bytes → Hosts G → Lower k last × List Point → Prop} (w : String) (parts : List Bytes)
    (u : P (some (hashAtX X w parts)) (d.saw [encode (label w :: parts)]) (z.1, z.2 ++ [hashPt w parts])) :
    WpL k last X (hashed w parts) d z P := by
  rintro r d' z' ⟨y, z₁, v, e, e'⟩
  obtain ⟨b, l⟩ := z
  obtain ⟨b₁, l₁⟩ := z₁
  obtain ⟨ey, eb, eq⟩ := lowerAct_hash v
  cases e; cases e'; subst ey; subst eb; subst eq
  exact u
theorem wp_grow {p : D G γ} {P : Option γ → Hosts G → Lower k last × List Point → Prop}
    (u : ∀ r d' z', z.2 ⊆ z'.2 → P r d' z') : WpL k last X p d z P := fun r d' z' v => by
  obtain ⟨q, e⟩ := lower_grow v
  exact u r d' z' (e ▸ List.subset_append_left ..)

variable (k last X) in
def Quiet (p : D G γ) : Prop := ∀ d z, WpL k last X p d z fun _ d' z' => d'.disk = d.disk ∧ d'.traces = d.traces ∧ z'.1 = z.1
theorem quiet_pure (a : γ) : Quiet k last X (pure a) := fun _ _ => (wpL_pure a).2 ⟨rfl, rfl, rfl⟩
theorem quiet_fail : Quiet k last X (failure : D G γ) := fun _ _ => wpL_failure.2 ⟨rfl, rfl, rfl⟩
theorem quiet_get : Quiet k last X (get : D G _) := fun _ _ => wpL_get.2 ⟨rfl, rfl, rfl⟩
theorem quiet_need (c : Prop) : Quiet k last X (Approvals.need c) := fun _ _ => (wpL_need c).2 ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem quiet_modify {f : Hosts G → Hosts G} (u : ∀ s, (f s).disk = s.disk ∧ (f s).traces = s.traces) :
    Quiet k last X (modify f : D G PUnit) := fun d _ => (wpL_modify f).2 ⟨(u d).1, (u d).2, rfl⟩
theorem quiet_hashed (w p) : Quiet k last X (hashed w p) := fun _ _ => wp_hashed w p ⟨rfl, rfl, rfl⟩
theorem quiet_ora (o) : Quiet k last X (ora o) := fun _ _ => wpL_ora ⟨rfl, rfl, rfl⟩
theorem quiet_bind {α : Type} {p : D G α} {f : α → D G γ} (u : Quiet k last X p) (v : ∀ a, Quiet k last X (f a)) :
    Quiet k last X (p >>= f) := fun d z => (wpL_bind p f).2 <| (u d z).mono fun r d₁ z₁ e => by
  cases r with
  | none => exact e
  | some a => exact (v a d₁ z₁).mono fun _ _ _ e' => ⟨e'.1.trans e.1, e'.2.1.trans e.2.1, e'.2.2.trans e.2.2⟩
theorem quiet_map {α : Type} {p : D G α} (f : α → γ) (u : Quiet k last X p) : Quiet k last X (f <$> p) := by
  rw [← bind_pure_comp]; exact quiet_bind u fun _ => quiet_pure _
theorem quiet_keyHash (r : Report) : Quiet k last X r.keyHash :=
  quiet_bind (quiet_ora _) fun _ => quiet_bind (quiet_hashed _ _) fun _ => quiet_hashed _ _
theorem quiet_holding (r : Report) : Quiet k last X (holding r) := quiet_map _ (quiet_hashed _ _)
theorem quiet_certified (f : File) : Quiet k last X (certified f) := by
  simp only [certified, verify, recompute, digest]
  repeat' first
    | with_reducible exact quiet_pure _ | with_reducible exact quiet_holding _ | with_reducible exact quiet_ora _
    | with_reducible refine quiet_bind ?_ fun _ => ?_
theorem quiet_own (h : Party G) (r : Report) : Quiet k last X (ownRecord k h r) := by
  unfold ownRecord
  refine quiet_bind quiet_get fun _ => ?_
  split
  · exact quiet_bind (quiet_keyHash _) fun _ => quiet_bind (quiet_keyHash _) fun _ => quiet_bind (quiet_need _) fun _ => quiet_pure _
  · exact quiet_fail
theorem quiet_word (w : OperatorCall G) (hw : ∀ h, w ≠ .restart h) : Quiet k last X (w.answer k) := by
  cases w <;> simp only [OperatorCall.answer]
  case restart => exact absurd rfl (hw _)
  all_goals
    repeat' first
      | with_reducible exact quiet_pure _ | with_reducible exact quiet_holding _ | with_reducible exact quiet_certified _
      | with_reducible exact quiet_own _ _ | with_reducible exact quiet_keyHash _ | with_reducible exact quiet_need _
      | with_reducible exact quiet_get | with_reducible exact quiet_hashed _ _
      | (with_reducible refine quiet_modify fun _ => ?_); exact ⟨rfl, rfl⟩
      | with_reducible refine quiet_map _ ?_
      | with_reducible refine quiet_bind ?_ fun _ => ?_
      | split

variable {b b' : Lower k last} {l l' : List Point} {y : Option Bytes} {H₀ : List Point}
theorem respond_points {c : ℕ} {cm pr : Bytes} (h : Approvals.Path (LowerAct k last X) (respond k c cm pr d) (b, l) (y, d') (b', l'))
    {τ : Trace G} (hτ : d.traces[c]? = some τ) (live : τ.live = true)
    (go : ¬ (τ.Stores ∧ d.read k (k.host τ.party) τ.new ≠ none)) :
    (τ.n = 0 → hashPt "rid" (sidIn τ.parts cm) ∈ l') ∧
      hashPt "view" [if τ.n = 0 then hashAtX X "rid" (sidIn τ.parts cm) else τ.digest, cm] ∈ l' := by
  suffices hw : WpL k last X (respond k c cm pr) d (b, l) (fun _ _ z' => (τ.n = 0 → hashPt "rid" (sidIn τ.parts cm) ∈ z'.2) ∧
      hashPt "view" [if τ.n = 0 then hashAtX X "rid" (sidIn τ.parts cm) else τ.digest, cm] ∈ z'.2) from hw y d' (b', l') h
  unfold respond
  rw [wpL_bind, wpL_get]
  simp only [hτ]
  rw [wpL_bind, wpL_need]
  refine ⟨fun _ => ?_, fun n => absurd live n⟩
  simp only
  rw [wpL_ite]
  refine ⟨fun u => absurd u go, fun _ => ?_⟩
  rw [wpL_ite]
  refine ⟨fun n0 => ?_, fun n0 => ?_⟩
  · rw [wpL_bind]
    refine wp_hashed _ _ ?_
    simp only
    rw [wpL_bind]
    refine wp_hashed _ _ (wp_grow fun _ _ z' s => ⟨fun _ => s ?_, ?_⟩)
    · simp [sidIn]
    · rw [if_pos n0]; exact s (by simp [sidIn])
  · rw [wpL_bind, wpL_pure]
    simp only
    rw [wpL_bind]
    refine wp_hashed _ _ (wp_grow fun _ _ z' s => ⟨fun u => absurd u n0, ?_⟩)
    rw [if_neg n0]; exact s (by simp)
theorem named_respond {c : ℕ} {cm pr : Bytes} (h : Approvals.Path (LowerAct k last X) (respond k c cm pr d) (b, l) (y, d') (b', l'))
    (u : Named X (H₀ ++ l) d b.1.1) : Named X (H₀ ++ l') d' b'.1.1 := by
  have grow : H₀ ++ l ⊆ H₀ ++ l' := by
    obtain ⟨q, e⟩ := lower_grow h
    have e' : l' = l ++ q := e
    rw [e', ← List.append_assoc]; exact List.subset_append_left ..
  have post := (respond_post k last X c cm pr d b l y d' b' l' h).2.2.2.2.2.2.2
  cases hτ : d.traces[c]? with
  | none =>
    simp only [hτ] at post
    obtain ⟨-, e1, e2, rfl, -⟩ := post
    exact u.same grow e2 e1 (closes_of rfl)
  | some τ =>
  simp only [hτ] at post
  by_cases live : τ.live = true
  swap
  · rw [if_pos live] at post
    obtain ⟨-, e1, e2, rfl, -⟩ := post
    exact u.same grow e2 e1 (closes_of rfl)
  rw [if_neg (not_not.2 live)] at post
  have lt : c < d.traces.length := (List.getElem?_eq_some_iff.1 hτ).1
  by_cases go : τ.Stores ∧ d.read k (k.host τ.party) τ.new ≠ none
  · rw [if_pos go] at post
    obtain ⟨-, e1, e2, rfl, -⟩ := post
    refine u.calm grow e2 (by rw [e1, List.length_set]) (fun c' τ' e => ?_) (closes_of rfl)
    rw [e1] at e
    by_cases ec : c = c'
    · subst ec
      rw [List.getElem?_set_self lt] at e
      exact ⟨τ, false, hτ, (Option.some.inj e).symm⟩
    · exact ⟨τ', τ'.live, by rwa [List.getElem?_set_ne ec] at e, rfl⟩
  rw [if_neg go] at post
  obtain ⟨p1, p2⟩ := respond_points h hτ live go
  obtain ⟨e1, q, y0, l2, hact, e2⟩ := post
  obtain ⟨-, ch, bb, f, ey, eb⟩ := lower_wire hact
  have R := wire_replied k X ch b.1.1 bb f c cm pr
  rw [← ey, ← eb] at R
  generalize b.1.1 = ws at u R
  generalize b'.1.1 = ws' at R ⊢
  generalize edg : hashAtX X "view" [if τ.n = 0 then hashAtX X "rid" (τ.parts ++ pieces (.replicate (cm.length / 64) 64) cm)
    else τ.digest, cm] = dg at e1 e2
  generalize er : (if τ.makes = true ∧ τ.n = 24 then { τ.r with rho := rhoOf fun l => (τ.fitted cm pr 0 l).1 }
    else if τ.makes = true ∧ τ.n = 26 then { τ.r with t := Moulin.Proof.reduced fun c =>
      (τ.fitted cm pr (c % (G.f (G.committee τ.party) + 1)) (c / (G.f (G.committee τ.party) + 1))).1 } else τ.r : Report) = r at e1 e2
  have others : ws'.links.length = ws.links.length ∧ ∀ c' ≠ c, ws'.links[c']? = ws.links[c']? := by
    rcases R with ⟨-, e, -⟩ | ⟨_, _, -, -, e, -⟩ <;> rw [e]
    · exact ⟨rfl, fun _ _ => rfl⟩
    · exact ⟨List.length_set, fun _ n => List.getElem?_set_ne (Ne.symm n)⟩
  have past : (y0.isSome ∨ ∃ l', ws'.links[c]? = some l' ∧ l'.isOpen = true) → ∃ l l', ws.links[c]? = some l ∧ l.isOpen = true ∧
      ws'.links[c]? = some l' ∧ (l.cut cm pr).isSome ∧ Links.Next l l' := by
    intro w
    rcases R with ⟨e0, e, n⟩ | ⟨l, l', m, op, e, v⟩
    · rcases w with w | ⟨l', m, op⟩
      · rw [e0] at w; cases w
      · rw [n l' (e ▸ m)] at op; cases op
    have m' : ws'.links[c]? = some l' := by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 m).1]
    rcases v with ⟨e0, n⟩ | v
    · rcases w with w | ⟨l'', m'', op'⟩
      · rw [e0] at w; cases w
      · rw [m'] at m''; cases m''; rw [n] at op'; cases op'
    · exact ⟨l, l', m, op, m', v⟩
  have moved (j : τ.joins = true) : Names X (H₀ ++ l') τ.parts τ.makes τ.new r.name r.rho r.t ∧
      ∃ cs, cs.length = τ.n + 1 ∧ Views X (H₀ ++ l') τ.parts cs dg ∧
        (τ.makes = true → (y0.isSome ∨ ∃ l', ws'.links[c]? = some l' ∧ l'.isOpen = true) →
          (24 ≤ τ.n → RhoOf G (G.committee τ.party) cs r.rho) ∧ (τ.n = 26 → TOf G (G.committee τ.party) cs r.t)) := by
    have T := u.traces c τ hτ j
    have hnm : r.name = τ.r.name := by rw [← er]; split_ifs <;> rfl
    refine ⟨?_, ?_⟩
    · rw [hnm]
      by_cases mk : τ.makes = true
      · have := T.names.mono grow; rw [mk] at this ⊢; exact this.makes
      · have : r = τ.r := by rw [← er, if_neg fun v => mk v.1, if_neg fun v => mk v.1]
        rw [this]; exact T.names.mono grow
    by_cases n0 : τ.n = 0
    · rw [if_pos n0] at edg p2
      exact ⟨[cm], by simp [n0], edg ▸ .first cm (List.mem_append_right _ (p1 n0)) (List.mem_append_right _ p2),
        fun _ _ => ⟨fun v => by omega, fun v => by omega⟩⟩
    rw [if_neg n0] at edg p2
    obtain ⟨cs, len, vw, rho⟩ := T.views n0
    refine ⟨cs ++ [cm], by simp [len], edg ▸ .next cs _ cm (vw.mono grow) (List.mem_append_right _ p2), fun mk w => ?_⟩
    obtain ⟨l₀, l₁, m, op, -, cut, -⟩ := past w
    obtain ⟨a1, a2, a3, a4⟩ := T.link mk l₀ m op
    have fit : FitOf G (G.committee τ.party) τ.n ((cs ++ [cm]).getD τ.n []) (τ.fitted cm pr) := by
      refine ⟨τ.party, pr, rfl, ?_, ?_⟩ <;> rw [show (cs ++ [cm]).getD τ.n [] = cm by simp [← len]]
      · rwa [cut_fitLink (a2 ▸ a1) a3, a2, a4] at cut
      · exact fitted_fitAt ..
    refine ⟨fun n24 => ?_, fun n26 => ?_⟩
    · by_cases e24 : τ.n = 24
      · rw [← er, if_pos ⟨mk, e24⟩]
        exact ⟨_, e24 ▸ fit, rfl⟩
      · have : r.rho = τ.r.rho := by rw [← er, if_neg fun v => e24 v.2]; split_ifs <;> rfl
        obtain ⟨v, a, e⟩ := rho mk (by omega) ⟨l₀, m, op⟩
        refine ⟨v, ?_, this.trans e⟩
        rwa [show (cs ++ [cm]).getD 24 [] = cs.getD 24 [] by
          simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]]
    · rw [← er, if_neg fun v => by omega, if_pos ⟨mk, n26⟩]
      exact ⟨_, n26 ▸ fit, rfl⟩
  refine ⟨by rw [e1, List.length_set, others.1]; exact u.len, fun c' τ' e j => ?_, fun x m => ?_⟩
  · rw [e1] at e
    by_cases ec : c = c'
    · subst ec
      rw [List.getElem?_set_self lt] at e
      obtain rfl := Option.some.inj e
      obtain ⟨nm, cs, len, vw, key⟩ := moved j
      refine ⟨nm, fun _ => ⟨cs, len, vw, fun mk n w => (key mk (.inr w)).1 (by simp only at n; omega)⟩, fun mk l' m op => ?_⟩
      obtain ⟨l₀, l₁, m₀, op₀, m₁, -, nx⟩ := past (.inr ⟨l', m, op⟩)
      rw [m] at m₁; cases m₁
      obtain ⟨a1, a2, a3, a4⟩ := (u.traces c τ hτ j).link mk l₀ m₀ op₀
      have hk : l₀.task.slots = 0 := by rw [a1]; rfl
      obtain ⟨nt, ns, ntr, nn⟩ := nx
      have nt' : l'.task = l₀.task := nt.resolve_right fun h => h.1 hk
      have nn' : l'.n = l₀.n + 1 := nn.resolve_right fun h => h.1 hk
      exact ⟨nt'.trans a1, ns.trans a2, ntr.trans a3, by rw [nn', a4]⟩
    · rw [List.getElem?_set_ne ec] at e
      exact (u.traces c' τ' e j).keep grow (fun l' x _ => by rwa [others.2 c' (Ne.symm ec)] at x) τ'.live
  · cases y0 with
    | none => exact (u.disk x (e2.2.1 ▸ m)).mono grow
    | some msg =>
      rw [e2.2.2] at m
      split_ifs at m with st
      swap
      · exact (u.disk x m).mono grow
      rcases List.mem_cons.1 m with rfl | m
      swap
      · exact (u.disk x m).mono grow
      obtain ⟨nm, cs, -, vw, key⟩ := moved st.1.1
      refine ⟨τ.parts, cs, τ.makes, nm, vw, fun mk => ?_⟩
      have n26 : τ.n = 26 := by have := st.1.2; rwa [if_pos mk] at this
      exact ⟨(key mk (.inl rfl)).1 (by omega), (key mk (.inl rfl)).2 n26⟩

theorem starting_point {j : Party G} {dd : Bytes} (h : Approvals.Path (LowerAct k last X) (starting k j dd d) (b, l) (y, d') (b', l'))
    {g rr} (hN : StartNeeds k X d j dd g rr) {v K roster sts nm : Bytes} {kind : Fin 256} {more : List Bytes}
    (hdec : decodeParts dd = some (v :: [kind] :: K :: roster :: sts :: nm :: more)) (hk : kind ≠ 1) :
    keyPoint X rr.rho rr.t ∈ l' := by
  suffices hw : WpL k last X (starting k j dd) d (b, l) (fun _ _ z' => keyPoint X rr.rho rr.t ∈ z'.2) from hw y d' (b', l') h
  obtain ⟨rfl, hap, hrr, -⟩ := (startNeeds_iff k hdec _ _).1 hN
  unfold starting
  rw [wpL_bind, wpL_get]
  simp only [hdec]
  rw [wpL_bind, wpL_need]
  refine ⟨fun _ => ?_, fun n => absurd hap n⟩
  simp only [← hrr]
  rw [if_pos hk, wpL_bind]
  unfold Report.keyHash
  rw [wpL_bind]
  refine wpL_ora ?_
  simp only
  rw [wpL_bind]
  refine wp_hashed _ _ ?_
  simp only
  exact wp_hashed _ _ (wp_grow fun _ _ z' s => s (List.mem_append_right _ (List.mem_singleton_self _)))
theorem lower_started {j : Party G} {dd : Bytes} (h : LowerAct k last X (.start j dd) (b, l) y (b', l')) :
    Added (fun l => l.party = j ∧ l.attempts = 0 ∧ l.n = 0 ∧ ∀ v K r more, decodeParts dd = some (v :: [1] :: K :: r :: more) →
      l.task = .keygen (G.committee j)) b.1.1 y b'.1.1 := by
  obtain ⟨-, ch, bb, f, ey, eb⟩ := lower_wire h
  rw [ey, eb]
  exact wire_started k X ch b.1.1 bb f j dd
theorem encode_decoded {dd : Bytes} {p : List Bytes} (h : decodeParts dd = some p) : decodeParts (encode p) = some p := by
  have : encode p = dd := by
    unfold decodeParts at h
    split at h
    · next w => rw [← Option.some.inj h]; exact w.choose_spec
    · cases h
  rw [this]; exact h
theorem started_names {j : Party G} {dd : Bytes} {g rr} (hN : StartNeeds k X d j dd g rr)
    (pt : ∀ (v K roster sts nm : Bytes) (kind : Fin 256) (more : List Bytes),
      decodeParts dd = some (v :: [kind] :: K :: roster :: sts :: nm :: more) → kind ≠ 1 → keyPoint X rr.rho rr.t ∈ H) :
    ∃ τ : Trace G, (afterStart d j dd g rr).traces = d.traces ++ [τ] ∧ (afterStart d j dd g rr).disk = d.disk ∧ τ.party = j ∧
      τ.n = 0 ∧ (τ.joins = true → Names X H τ.parts τ.makes τ.new τ.r.name τ.r.rho τ.r.t) ∧
      (τ.makes = true → ∃ v K r more, decodeParts dd = some (v :: [1] :: K :: r :: more)) := by
  obtain ⟨v, kind, K, roster, sts, nm, more, hdec, hg, -, hrr, hk⟩ := hN
  simp only [afterStart, hdec]
  refine ⟨_, rfl, trivial, rfl, rfl, fun jn => ⟨encode_decoded hdec, v, kind, K, roster, sts, more, ?_, rfl, rfl, fun n =>
    ⟨pt _ _ _ _ _ _ _ hdec n, (hk n).2.2⟩⟩, fun mk => ?_⟩
  · simp only at jn
    rw [if_pos jn] at hrr
    rw [if_neg (of_decide_eq_true jn).1] at hg
    obtain ⟨gr, e1, e2⟩ := Option.map_eq_some_iff.1 hrr.symm
    have := List.find?_some (hg.symm.trans e1)
    simp only [decide_eq_true_eq] at this
    show _ = v :: [kind] :: K :: roster :: sts :: rr.name :: more
    rw [← e2, this.2.2.1]
  · have k1 : kind = 1 := of_decide_eq_true mk
    subst k1
    exact ⟨_, _, _, _, rfl⟩
theorem named_start {j : Party G} {dd : Bytes} (h : Approvals.Path (LowerAct k last X) (starting k j dd d) (b, l) (y, d') (b', l'))
    (u : Named X (H₀ ++ l) d b.1.1) : Named X (H₀ ++ l') d' b'.1.1 := by
  have grow : H₀ ++ l ⊆ H₀ ++ l' := by
    obtain ⟨q, e⟩ := lower_grow h
    have e' : l' = l ++ q := e
    rw [e', ← List.append_assoc]; exact List.subset_append_left ..
  rcases starting_post k last X j dd d b l y d' b' l' h with ⟨-, -, e, rfl, -⟩ | ⟨g, rr, -, q, hact, -, e⟩ | ⟨g, rr, hN, q, m, hact, -, e⟩
  · exact u.same grow (congrArg Hosts.disk e :) (congrArg Hosts.traces e :) (closes_of rfl)
  · rcases lower_started hact with ⟨-, v⟩ | ⟨v, -⟩
    · exact u.same grow (congrArg Hosts.disk e :) (congrArg Hosts.traces e :) (closes_of v)
    · cases v
  rcases lower_started hact with ⟨v, -⟩ | ⟨-, l₁, ln, a1, a2, a3, a4⟩
  · cases v
  obtain ⟨τ, e1, e2, s, n0, nm, mk⟩ := started_names (H := H₀ ++ l') hN fun v K roster sts nm kind more hdec n =>
    List.mem_append_right _ (starting_point h hN hdec n)
  refine u.snoc grow ((congrArg Hosts.disk e :).trans e2) ((congrArg Hosts.traces e :).trans e1) ln fun jn =>
    ⟨nm jn, fun n => absurd n0 n, fun mk' l₂ m₂ _ => ?_⟩
  rw [ln, List.getElem?_concat_length] at m₂
  obtain rfl := Option.some.inj m₂
  obtain ⟨_, _, _, _, hdec⟩ := mk mk'
  exact ⟨s ▸ a4 _ _ _ _ hdec, a1.trans s.symm, a2, a3.trans n0.symm⟩
theorem named_online {c : ℕ} {data : Bytes} (h : Approvals.Path (LowerAct k last X) (Approvals.act k (.sign c data) d) (b, l) (y, d') (b', l'))
    (u : Named X (H₀ ++ l) d b.1.1) : Named X (H₀ ++ l') d' b'.1.1 := by
  suffices hw : WpL k last X (Approvals.act k (.sign c data)) d (b, l) (fun _ d' z' => Named X (H₀ ++ z'.2) d' z'.1.1.1) from
    hw y d' (b', l') h
  unfold Approvals.act
  rw [wpL_bind, wpL_get]
  simp only
  split
  swap
  · exact wpL_failure.2 u
  rename_i τ _ _ m _
  rw [wpL_bind, wpL_need]
  refine ⟨fun hn => ?_, fun _ => u⟩
  simp only
  rw [wpL_bind, wpL_set]
  simp only
  rw [wpL_bind, wpL_pass]
  rintro y0 ⟨b₁, l₁⟩ hact
  obtain ⟨s, ch, bb, f, ey, eb⟩ := lower_wire hact
  have grow : H₀ ++ l ⊆ H₀ ++ l₁ := List.append_subset.2 ⟨List.subset_append_left .., fun _ v => List.mem_append_right _ (s v)⟩
  rcases wire_signed k X ch b.1.1 bb f c data with ⟨v, w⟩ | ⟨v, l₂, w, -⟩ <;> rw [← ey] at v <;> rw [← eb] at w
  · subst v
    exact u.same grow rfl rfl (closes_of w)
  · obtain ⟨msg, rfl⟩ := Option.isSome_iff_exists.1 v
    simp only [id]
    rw [wpL_bind, wpL_modify]
    exact (wpL_pure _).2 (u.snoc grow rfl rfl w fun j => absurd j hn.2.1)

theorem named_gate {x : Approvals.Call G} {r} (h : GateRun k last X (.inl x) (d, b, l) r (d', b', l'))
    (u : Named X (H₀ ++ l) d b.1.1) : Named X (H₀ ++ l') d' b'.1.1 := by
  have grow : H₀ ++ l ⊆ H₀ ++ l' := by
    obtain ⟨q, e⟩ := lower_grow h
    have e' : l' = l ++ q := e
    rw [e', ← List.append_assoc]; exact List.subset_append_left ..
  have pass {x : ByteMove G} {r : x.Reply} (h : Approvals.Path (LowerAct k last X) ((·, d) <$> call x) (b, l) (r, d') (b', l'))
      (h1 : ∀ j d, x ≠ .start j d) (h2 : ∀ c a b, x ≠ .reply c a b) (h3 : ∀ c d, x ≠ .sign c d) : Named X (H₀ ++ l') d' b'.1.1 := by
    obtain ⟨y, ⟨b1, l1⟩, hact, e1, e2⟩ := h
    obtain ⟨-, rfl⟩ := Prod.mk.inj e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    exact u.same grow rfl rfl (lower_closes hact h1 h2 h3).2
  rcases x with w | x
  · by_cases hw : ∃ j, w = .restart j
    · obtain ⟨j, rfl⟩ := hw
      obtain ⟨e1, e2⟩ := h
      obtain ⟨-, rfl⟩ := Prod.mk.inj e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
      refine u.calm grow rfl (List.length_map _) (fun c τ' e => ?_) (closes_of rfl)
      simp only [List.getElem?_map, Option.map_eq_some_iff] at e
      obtain ⟨τ, a, rfl⟩ := e
      exact ⟨τ, _, a, rfl⟩
    · obtain ⟨e1, e2, e3⟩ := quiet_word w (fun j e => hw ⟨j, e⟩) d (b, l) _ _ _ h
      exact u.same grow e1 e2 (closes_of (congrArg (fun b : Lower k last => b.1.1.links) e3))
  cases x with
  | start => exact named_start h u
  | reply => exact named_respond h u
  | sign => exact named_online h u
  | committee ρ data =>
    suffices hw : WpL k last X (Approvals.act k (.committee ρ data)) d (b, l) (fun _ d' z' => d'.disk = d.disk ∧ d'.traces = d.traces ∧
        Closes b.1.1 z'.1.1.1) from let ⟨e1, e2, e3⟩ := hw _ _ _ h; u.same grow e1 e2 e3
    unfold Approvals.act
    rw [wpL_bind, wpL_pass]
    rintro y0 ⟨b₁, l₁⟩ hact
    have cl := (lower_closes hact nofun nofun nofun).2
    cases y0 with
    | none => exact ⟨rfl, rfl, cl⟩
    | some m =>
      simp only [id]
      rw [wpL_bind]
      refine wp_hashed _ _ ?_
      simp only
      rw [wpL_bind, wpL_modify]
      exact (wpL_pure _).2 ⟨rfl, rfl, cl⟩
  | abort c =>
    suffices hw : WpL k last X (Approvals.act k (.abort c)) d (b, l) (fun _ d' z' => d' = d ∧ Closes b.1.1 z'.1.1.1) from
      let ⟨e1, e3⟩ := hw _ _ _ h; u.same grow (congrArg Hosts.disk e1) (congrArg Hosts.traces e1) e3
    unfold Approvals.act
    rw [wpL_bind, wpL_get]
    simp only
    rw [wpL_bind, wpL_need]
    refine ⟨fun _ => ?_, fun _ => ⟨rfl, closes_of rfl⟩⟩
    simp only
    rw [wpL_pass]
    rintro y0 ⟨b₁, l₁⟩ hact
    exact ⟨rfl, (lower_closes hact nofun nofun nofun).2⟩
  | ora => exact pass h nofun nofun nofun
  | fn => exact pass h nofun nofun nofun
  | outside => exact pass h nofun nofun nofun
  | hedge => exact pass h nofun nofun nofun
  | refused => exact pass h nofun nofun nofun
theorem named_path {p : Dn G γ} {z z' : Hosts G × Lower k last × List Point} {a : γ}
    (hp : Approvals.Path (GateRun k last X) p z a z') (u : Named X (H₀ ++ z.2.2) z.1 z.2.1.1.1) :
    Named X (H₀ ++ z'.2.2) z'.1 z'.2.1.1.1 := by
  induction p generalizing z with
  | ret a => obtain ⟨-, rfl⟩ := hp; exact u
  | draw _ g ih => obtain ⟨c, hc⟩ := hp; exact ih c hc u
  | ask x g ih =>
    obtain ⟨y, ⟨d1, b1, l1⟩, ha, hc⟩ := hp
    rcases x with x | e
    exacts [ih y hc (named_gate ha u), e.elim]
end Refine.MoulinMajorityFull.OneName
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common Refine.MoulinMajorityFull.OneName
variable {G : Setup} {α β : Type} (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool)

theorem names_first (X : Tables) : ∀ s, ∀ t ∈ ((fedQ k N fin out last).first X s).support, NamesSeen X t.2 t.1 := by
  obtain ⟨A, B, hA, hB, hF⟩ := first_form k N fin out last
  intro s t ht
  have e : (fedQ k N fin out last).first X s = PMF.pure (((({ pk := fun h => (k.K.gen (s h)).1 } : St G),
      (({ pk := fun h => (k.K.gen (s h)).1 } : Hosts G), ((A s, ((), (GameState.init : GameState G))), B s))) :
        (beside k (relayPlain k N fin) out last).σ), []) := by
    show tracedAt X.pt ((fun r => r.1.2) <$> (popFeed (Party G → Dig)
      (Hop.raise ((beside k (relayPlain k N fin) out last).first ())) [s]).via (toPoint k (relayPlain k N fin) out last)) = _
    rw [hF, popFeed_pop ⟨rfl, HEq.rfl⟩, cast_eq]
    rfl
  rw [e] at ht
  rw [(PMF.mem_support_pure_iff _ _).1 ht]
  exact ⟨clean_nil, (congrArg List.length (hA s).2.1).symm, fun c τ e => by simp [Beside.held] at e,
    fun y m => by simp [Beside.held] at m⟩

theorem names_step {X : Tables} {hist : List Point} {t : Beside k N fin out last} (x : Move G) (u : Fin 3 → Sixty)
    (hs : NamesSeen X hist t) : ∀ res ∈ ((fedQ k N fin out last).step X x u t).support, ¬ Stop X x u hist res.2.2 →
      NamesSeen X (x.keep hist res.2.2) res.2.1 := by
  intro res hres hstop
  obtain ⟨s', d', b', hpath, e⟩ := fed_path k N fin out last X x u t res hres
  rw [e]
  have move (hx : x.isOra = false) : NamesSeen X (x.keep hist res.2.2) ((s', d', unfeed b') : Beside k N fin out last) := by
    rw [Move.keep, hx, if_neg (by simp)]
    exact ⟨hs.clean.step fun c => hstop ⟨hx, .inr (.inr c)⟩, named_path (H₀ := hist) hpath (by rw [List.append_nil]; exact hs.named)⟩
  cases x with
  | ora z =>
    obtain ⟨y, ⟨d1, b1, l1⟩, ha, -, e2⟩ := hpath
    obtain ⟨-, rfl, rfl, -⟩ := gateRun_ora ha
    obtain ⟨rfl, e3⟩ := Prod.mk.inj e2
    obtain ⟨rfl, -⟩ := Prod.mk.inj e3
    exact ⟨hs.clean, hs.named⟩
  | fn f =>
    obtain ⟨y, ⟨d1, b1, l1⟩, ha, -, e2⟩ := hpath
    obtain ⟨-, rfl, rfl, -⟩ := gateRun_fn ha
    obtain ⟨rfl, e3⟩ := Prod.mk.inj e2
    obtain ⟨rfl, -⟩ := Prod.mk.inj e3
    exact ⟨hs.clean, hs.named⟩
  | _ => exact move rfl
end Refine.MoulinMajorityFull
