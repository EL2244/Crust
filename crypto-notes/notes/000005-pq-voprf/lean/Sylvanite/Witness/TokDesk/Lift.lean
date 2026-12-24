import Sylvanite.Witness.TokDesk.Checks
import Sylvanite.Witness.TokDesk.TieLaws
import Sylvanite.Proof.Math.Tokens.HandlesA
import Sylvanite.Proof.Math.Privacy.Short
import Sylvanite.Proof.Impl.Tokens.VisitSuites
/-! From runs of the kernel to the game. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Impl.Tok.Cl.Wit Engine Gate Tok.Ind Tok.Client Function

/-! ### Challengers pass the steps on -/
section
variable {B : Lib} {μ : Mach B} {v : accept.Config → Bool} {α β γ σ : Type}

def hushed : Query lists → Bool | .start .. | .go .. => false | _ => true

inductive Thin (f : β → View) (st : β → σ) : Game M₀ lists β → Prop
  | done (a) : (∀ t, dress (f a).1 t = pure ((f a).1, t)) → Thin f st (.pure a)
  | quiet (q k) : hushed q → (∀ r, Thin f st (k r)) → Thin f st (.query (.inr q) k)
  | start (h x j) (g : Option Out → β) (z) : (∀ o, f (g o) = (o, none) ∧ st (g o) = z) →
      Thin f st (.query (.inr (.start h x j)) fun o => .pure (g o))
  | go (h x) (g : Option Out → β) (z) : (∀ o, f (g o) = (o, none) ∧ st (g o) = z) →
      Thin f st (.query (.inr (.go h x)) fun o => .pure (g o))

theorem run_bind (c : Game M₀ lists α) (k : α → Game M₀ lists β) (s) :
    run μ v (c >>= k) s = (run μ v c s).bind fun r => run μ v (k r.1) r.2 := by
  induction c generalizing s with
  | pure => rfl
  | query q g ih => rcases q with q | q; exacts [rfl, ih _ _]
  | sample => rfl

theorem wrap_query (q k) (s) : wrap (dressed μ v) (.query (.inr q) k : Game M₀ lists α) s =
    dressed μ v q s >>= fun o => wrap (dressed μ v) (k o.1) o.2 := by
  rw [wrap_eq, Comp.sim_query]; simp only [← wrap_eq]; rfl

theorem Thin.plays {f : β → View} {st : β → σ} {c} (h : Thin f st c) {s r s'} (e : run μ v c s = some (r, s')) (t)
    (F : View → σ → St B × Tape → Plain γ) : (wrap (dressed μ v) c (s, t) >>= fun o => F (f o.1) (st o.1) o.2) =
      dress (f r).1 t >>= fun x => F (x.1, (f r).2) (st r) (s', x.2) := by
  induction h generalizing s with
  | done a h => cases e; rw [h]; rfl
  | quiet q k h _ ih =>
    rw [wrap_query, show dressed μ v q (s, t) = pure ((box μ v q s).1, (box μ v q s).2, t) by cases q <;> first | rfl | cases h]
    exact ih _ e
  | start h x j g z p | go h x g z p =>
    cases e
    simp only [wrap_query, dressed, bind_map_left, bind_assoc, wrap_pure, p]
    exact congrArg _ (funext fun x => by erw [pure_bind]; simp only [p])

noncomputable def dressAll : List View → Tape → Plain (List View × Tape)
  | [], t => pure ([], t)
  | x :: l, t => dress x.1 t >>= fun o => (fun y => ((o.1, x.2) :: y.1, y.2)) <$> dressAll l o.2

theorem script_run {G : Type} {RG : G → Type} {κ : ∀ q : G, σ → Game M₀ lists (RG q × σ)} {f : ∀ q, RG q → View}
    (h : ∀ q z, Thin (fun o => f q o.1) (·.2) (κ q z)) (l z s t) {tr s'}
    (e : run μ v (Prod.fst <$> wrap κ (script f l) z) s = some (tr, s')) :
    Prod.fst <$> wrap (dressed μ v) (Prod.fst <$> wrap κ (script f l) z) (s, t) = Prod.fst <$> dressAll tr t := by
  induction l generalizing z s t tr with
  | nil => cases e; rfl
  | cons q l ih =>
    simp only [script, wrap_bind, wrap_call, map_bind, wrap_map, Functor.map_map] at e ⊢
    rw [run_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r, s₁⟩, e₁, e⟩ := e
    rw [show ∀ (g : List View × σ → List View) (c : Game M₀ lists _), g <$> c = c >>= fun a => pure (g a) from fun _ _ => rfl,
      run_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨⟨tr', z'⟩, s₂⟩, e₂, e⟩ := e
    cases e
    refine ((h q z).plays e₁ t fun x z y => (fun o => x :: o.1.1) <$> wrap (dressed μ v) (wrap κ (script f l) z) y).trans ?_
    simp only [dressAll, map_bind, Functor.map_map]
    refine congrArg _ (funext fun x => ?_)
    have := congrArg ((fun y => (x.1, (f q r.1).2) :: y) <$> ·) (ih r.2 s₁ x.2 (tr := tr') (by
      rw [show ∀ (c : Game M₀ lists _), Prod.fst <$> c = c >>= fun a => pure a.1 from fun _ => rfl, run_bind, e₂]; rfl))
    simpa only [wrap_map, Functor.map_map] using this
end

theorem thin_ask {β σ} {f : β → View} {st : β → σ} (q) (g : Query.Ans q → β) (z) (h : ∀ o, f (g o) = see q o ∧ st (g o) = z) :
    Thin f st (g <$> call (RG := Query.Ans) q) := by
  cases q
  case start => exact .start _ _ _ g z h
  case go => exact .go _ _ g z h
  all_goals exact .quiet _ _ rfl fun r => .done _ fun _ => by rw [(h r).1]; rfl

theorem thin_veil (b q z) : Thin (fun o => seeSwap q o.1) (·.2) (veil (M := M₀) lists 600 day b q z) := by
  rcases q with (_ | _ | _ | _ | _ | _) | _ | _ <;> simp only [veil] <;> repeat' first
    | exact thin_ask _ _ _ fun _ => ⟨rfl, rfl⟩ | exact .done _ fun _ => rfl
    | refine .quiet _ _ rfl fun _ => ?_ | split

theorem thin_pure {α β σ} {f : β → View} {st : β → σ} {a : α} {k} (h : Thin f st (k a)) : Thin f st ((Comp.pure a).bind k) := h

theorem thin_picked (b q z) : Thin (fun o => seePick q o.1) (·.2) (picked (M := M₀) lists 600 day b q z) := by
  rcases q with (_ | _ | _ | _ | _ | _) | ⟨_, _, _, _⟩ <;> rcases z with _ | ⟨_, _⟩ <;> simp only [picked] <;> repeat' first
    | exact thin_ask _ _ _ fun _ => ⟨rfl, rfl⟩ | exact .done _ fun _ => rfl
    | refine .quiet _ _ rfl fun _ => ?_ | split | refine thin_pure ?_

theorem script_direct (l) : script see l = Prod.fst <$> wrap (fun q (u : Unit) => (·, u) <$> call (RG := Query.Ans) q) (script see l) () := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [script, wrap_bind, wrap_call, map_bind, wrap_map, Functor.map_map, bind_map_left]
    exact congrArg _ (funext fun a => (congrArg (_ <$> ·) ih).trans (Functor.map_map ..))

/-! ### The library -/

theorem ask_wf : ∀ s ∈ sites, (ask s).challenge.WF := by unfold Challenge.WF IsName; decide +kernel
theorem ask_len : ∀ s ∈ sites, (ask s).text.length ≤ 2 ^ 20 := by decide +kernel
theorem offers_ask (s) (h : s ∈ sites) : L.readOffers (ask s).text = [offerOf (ask s)] := by
  have : readOffers (ask s).text = [ask s] := readOffers_text ⟨ask_wf s h, by rintro _ ⟨⟩, .inl rfl⟩ (ask_len s h)
  show (readOffers _).map _ = _
  rw [this]; rfl

theorem lib_eq : L' = L := by
  have j (d : Directory) (h : d.WF) (l : d.json.length ≤ 65536) (s : Dir.shipped d 604800 = some ⟨d, 0⟩) {t : Bytes} {now} (a : 8 ≤ t.length)
      (e : t.drop 8 = d.json) : L.list t 604800 now =
      if min (beVal (t.take 8) + 604800) top < now then .error .directory else .ok ⟨d, 0⟩ := by
    simp only [if_neg a.not_gt, e, readDirectory_json h l, Option.elim_some, s]; rfl
  have ext : ∀ a b c d e, a = L.list → b = L.readOffers → c = L.sha → d = L.allows → e = L.split →
      ({ L with list := a, readOffers := b, sha := c, allows := d, split := e } : Lib) = L := by
    rintro _ _ _ _ _ rfl rfl rfl rfl rfl; rfl
  refine ext _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · funext t w now
    split
    · rename_i h; obtain ⟨a, e, rfl⟩ := h
      exact (j _ listed_wf (by rw [← listing_eq]; decide +kernel) (by decide +kernel) a (e.trans listing_eq)).symm
    split
    · rename_i h; obtain ⟨a, e, rfl⟩ := h
      exact (j _ older_wf (by decide +kernel) (by decide +kernel) a e).symm
    · rfl
  · funext f
    split
    · rename_i s h
      obtain rfl : f = (ask s).text := of_decide_eq_true (List.find?_some (p := fun s => decide (f = (ask s).text)) h)
      exact (offers_ask s (List.mem_of_find?_eq_some h)).symm
    · rfl
  · funext t
    rcases e : sums.lookup t with _ | x
    · rfl
    · exact sums_eq (t, x) (by obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e; simp [e])
  · funext a b; exact decide_eq_decide.2 .rfl
  · funext b k n
    split
    · rename_i x h
      split
      · rename_i p; obtain ⟨rfl, rfl⟩ := p
        obtain rfl : b = body x := of_decide_eq_true (List.find?_some (p := fun x => decide (b = body x)) h)
        have l : (part x).length = K.response := by simp [part]; rfl
        have := (readResponses_iff (ks := List.replicate 2 K) (by decide +kernel) (by decide) (body x) [some (part x), some (part x)]).2
          ⟨.cons (by simp [l]) (.cons (by simp [l]) .nil), rfl⟩
        show _ = orElse .malformed (readResponses (List.replicate 2 K) (body x))
        rw [this]; rfl
      · rfl
    · rfl

theorem valid_conf {n : Usize} (h : n = 8#usize ∨ n = 1#usize) : valid (conf n) = true := by
  obtain ⟨r, e, k⟩ := WP.spec_imp_exists (kind_spec (conf n).kind.value)
  have : Tok.kind (conf n).kind.value.val = some (kindV (conf n).kind) := by rcases h with rfl | rfl <;> decide +kernel
  obtain ⟨x, rfl, hx⟩ := Option.map_eq_some_iff.1 (k.symm.trans this)
  have c : cfgV { (conf n) with kind := x } = cfgV (conf n) := by simp [cfgV, hx]
  have ok : accept.config_ok { (conf n) with kind := x } = .ok true := config_ok_complete _ (c ▸ by
    rcases h with rfl | rfl <;> constructor <;> first | decide +kernel | simp [cfgV, conf, cfg, cellV, vec, bytesV, kindV])
  have v : val (kind.kind (conf n).kind.value) = some (some x) := by simp [e, val]
  have d : cfgV (completed (conf n)) = cfgV (conf n) := by rw [completed, v]; exact c
  refine @decide_eq_true _ (_) ⟨by rcases h with rfl | rfl <;> decide +kernel, ⟨rfl, rfl⟩, ?_, rfl, ?_⟩
  · simp only [Visits.heads, d]; rcases h with rfl | rfl <;> decide +kernel
  · rw [Engine.admitted, v, Option.join_some, Option.bind_some, if_pos ⟨by rcases h with rfl | rfl <;> decide +kernel,
      by simp [ok, val], hx.trans (by rcases h with rfl | rfl <;> decide +kernel)⟩]; rfl

theorem valid_eq : valid' = valid := funext fun c => by
  by_cases a : c = conf 8#usize; · simp [valid', a, valid_conf (.inl rfl)]
  by_cases b : c = conf 1#usize; · simp [valid', b, valid_conf (.inr rfl)]
  simp [valid', a, b]

theorem sym_eq (μ : Kind') (A) : sym μ A = (run (μ L) valid A {}).map (·.1) := by
  have (B) (e : B = L) : (run (μ B) valid A {}).map (·.1) = (run (μ L) valid A {}).map (·.1) := by subst e; rfl
  rw [sym, valid_eq]; exact this _ lib_eq

end Sylvanite.Tok.Desk.Weak
