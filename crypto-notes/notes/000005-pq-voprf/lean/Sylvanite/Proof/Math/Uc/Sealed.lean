import Sylvanite.Spec.Uc.Sealed
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Uc.RefuseBase
import Sylvanite.Proof.Math.Uc.RareInv
import Sylvanite.Proof.Math.Final.TransferLeak
/-! Behind the filter of Spec/Uc/Sealed, at most `m` responses with a deviation are accepted. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

/-- All results satisfy `p` when all answers satisfy `ok`. -/
def Comp.Given {Q : Type} {R : Q → Type} {α : Type} (ok : ∀ q, R q → Prop) (p : α → Prop) : Comp Q R α → Prop
  | .pure a => p a
  | .query q k => ∀ r, ok q r → Given ok p (k r)
  | .sample _ k => ∀ r, Given ok p (k r)

namespace Comp.Given
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type} {ok : ∀ q, R q → Prop} {p : α → Prop}

theorem then' {q : β → Prop} {c : Comp Q R β} (hc : Given ok q c) {k : β → Comp Q R α}
    (h : ∀ b, q b → Given ok p (k b)) : Given ok p (c >>= k) := by
  induction c with
  | pure a => exact h _ hc
  | query _ _ ih => exact fun r e => ih r (hc r e)
  | sample _ _ ih => exact fun r => ih r (hc r)

theorem triv (c : Comp Q R β) : Given ok (fun _ => True) c := by
  induction c with
  | pure a => trivial
  | query _ _ ih => exact fun r _ => ih r
  | sample _ _ ih => exact ih

theorem bind (c : Comp Q R β) {k : β → Comp Q R α} (h : ∀ b, Given ok p (k b)) : Given ok p (c >>= k) :=
  (triv c).then' fun b _ => h b

theorem map (c : Comp Q R β) {k : β → α} (h : ∀ b, p (k b)) : Given ok p (k <$> c) := bind c h

theorem map' {q : β → Prop} {c : Comp Q R β} (hc : Given ok q c) {k : β → α} (h : ∀ b, q b → p (k b)) :
    Given ok p (k <$> c) := hc.then' h

theorem sim {ok' : ∀ q, R' q → Prop} {h : ∀ q, σ → Comp Q' R' (R q × σ)} (I : σ → Prop)
    (step : ∀ q s, I s → Given ok' (fun o => I o.2) (h q s)) (c : Comp Q R α) {s} (hs : I s) :
    Given ok' (fun o => I o.2) (c.sim h s) := by
  induction c generalizing s with
  | pure a => exact hs
  | query q _ ih => exact (step q s hs).then' fun o ho => ih o.1 ho
  | sample _ _ ih => exact fun r => ih r hs

theorem leaves {h : ∀ q, σ → Comp Q' R' (R q × σ)} (hh : ∀ q s, Leaves (fun o => ok q o.1) (h q s))
    {c : Comp Q R α} (hc : Given ok p c) (s : σ) : Leaves (fun o => p o.1) (c.sim h s) := by
  induction c generalizing s with
  | pure a => exact .pure hc
  | query q _ ih => exact (hh q s).then' fun o ho => ih o.1 (hc _ ho) _
  | sample _ _ ih => exact .sample fun r => ih r (hc r) s
end Comp.Given

namespace Final.Uc
open Model
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α : Type} {m : ℕ}

variable (P) in
/-- A load returns the reference of the key that it returns. -/
def LoadsRef : ∀ q : ((Rom Q A).E ⊕ Q) ⊕ (KQ ⊕ Q × Point),
    SumR (SumR (Rom Q A).RE fun _ => A) (SumR (KQ.Ans P) fun _ => A) q → Prop
  | .inr (.inl (.load _)), r => r.1.2 = r.2.map S.cref
  | _, _ => True

theorem loads_close (q s) : Leaves (fun o => LoadsRef P q o.1) (closeStep U q s) := by
  have t : ∀ {β} (c : RProg Q Point A β), Leaves (fun _ => True) c := fun c => by
    simpa using Leaves.map (p := fun _ => True) (k := id) c fun _ => trivial
  rcases q with q | (_ | l | _ | _) | q
  case inr.inl.load =>
    refine Leaves.of_subst ?_ _
    obtain ⟨s, L⟩ := s
    have : Leaves (fun o => o.1.2 = o.2.keys.getLast?.join.map S.cref) (S.clients ⊤ (.load l) s.clients) := by
      rcases l with _ | _ <;> simp only [Scheme.clients]
      · exact .bind _ fun _ => .pure (by simp)
      · split
        · exact .pure (by simp)
        · exact .bind _ fun _ => .pure (by simp)
    exact (this.of_sim _ _).then' fun o e => .pure e
  all_goals exact t _

/-- The filter's notes agree with the hybrid's books. -/
structure Wired (m : ℕ) (c : Wire) (s : Hyb C) : Prop where
  keys : c.keys = s.f.keys
  held : c.held = s.cks.map (·.map S.cref)
  sessions : c.sessions = s.f.sessions.map (·.map fun e => (e.ref, e.tag, e.req))
  answers : c.answers = s.f.answers
  fresh : ∀ j e, s.f.sessions[j]? = some (some e) → j ∉ c.done → e.isOpen
  count : s.flags.odd ∨ s.mauled ≤ c.altered
  limit : c.altered ≤ m

theorem Wired.of {c : Wire} {s s' : Hyb C} (h : Wired m c s) (e1 : s'.f.keys = s.f.keys)
    (e2 : s'.cks = s.cks) (e3 : s'.f.sessions = s.f.sessions) (e4 : s'.f.answers = s.f.answers)
    (e5 : s'.flags.odd = s.flags.odd) (e6 : s'.mauled = s.mauled) : Wired m c s' :=
  ⟨e1 ▸ h.keys, e2 ▸ h.held, e3 ▸ h.sessions, e4 ▸ h.answers, e3 ▸ h.fresh, e5 ▸ e6 ▸ h.count, h.limit⟩

theorem wired_hash {c : Wire} {s : Hyb C} (h : Wired m c s) (q : Q) :
    Given (LoadsRef P) (fun o => Wired m c o.2) (hybHash P q s) := by
  unfold hybHash
  dsimp only
  split
  · refine .bind _ fun ⟨i, k⟩ => ?_
    dsimp only
    split
    · refine .bind _ fun c => ?_
      split
      · split
        · refine .map _ fun _ => ?_
          dsimp only
          split
          · exact h
          split
          · rename_i e; rw [spend_eq e]; exact h.of rfl rfl rfl rfl rfl rfl
          · exact h.of rfl rfl rfl rfl rfl rfl
        · exact .map _ fun _ => h
      · exact .map _ fun _ => h
    · exact .map _ fun _ => h
  · exact .map _ fun _ => h

theorem wired_call {c : Wire} {s : Hyb C} (h : Wired m c s) (q : Call free)
    (hq : ∀ j r, q = .cli (.finish j r) → c.alters j r → c.altered < m) :
    Given (LoadsRef P) (fun o => Wired m (c.note q o.1) o.2) (hybCall U bytes v lim q s) := by
  have val : ∀ sk i t x, Given (LoadsRef P) (fun o => Wired m c o.2) (hybValue (P := P) bytes sk i t x s) :=
    fun _ _ _ _ => .bind _ fun _ => .bind _ fun _ => h.of rfl rfl rfl rfl rfl rfl
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | ⟨k, t, xs⟩ | ⟨j, resp⟩ <;> simp only [hybCall]
  · exact .map _ fun _ => h
  · exact .map _ fun _ => ⟨congrArg (· ++ _) h.keys, h.held, h.sessions, h.answers, h.fresh,
      h.count.imp_left .inl, h.limit⟩
  · exact .map _ fun _ => by dsimp only; split; exacts [h, h.of rfl rfl rfl rfl rfl rfl]
  · exact .map _ fun _ => h
  · refine .map _ fun r => ?_
    rcases r with ⟨_, _ | _⟩
    · exact h
    · simp only [Option.elim_some]
      rw [grant_eq]
      exact ⟨h.keys, h.held, h.sessions, congrArg (_ :: ·) h.answers, h.fresh, h.count, h.limit⟩
  · refine .bind _ fun _ => ?_
    split
    · exact (val ..).map' fun _ e => e
    · exact h
  · refine .bind _ fun _ => ?_
    split
    · exact (val ..).then' fun _ e => .map _ fun _ => e
    · exact h
  · exact fun r e => ⟨h.keys, by simp only [Wire.note, h.held, List.map_append]; rw [e]; rfl,
      h.sessions, h.answers, h.fresh, h.count.imp_left .inl, h.limit⟩
  · have new : ∀ {a : Option Session} (ha : ∀ e ∈ a, e.isOpen) j e,
        (s.f.sessions ++ [a])[j]? = some (some e) → j ∉ c.done → e.isOpen := fun ha j e x y => by
      rcases lt_or_ge j s.f.sessions.length with l | l
      · exact h.fresh j e (by rwa [List.getElem?_append_left l] at x) y
      · rw [List.getElem?_append_right l] at x
        exact ha e (by simpa [eq_comm] using List.mem_of_getElem? x)
    have hk : c.held[k]?.join = s.cks[k]?.join.map S.cref := by
      rw [h.held, List.getElem?_map]; rcases s.cks[k]? with _ | _ | _ <;> rfl
    split
    · rename_i e
      exact ⟨h.keys, h.held, by simp [Wire.note, h.sessions], h.answers, new (by simp), h.count, h.limit⟩
    · rename_i ck e
      refine .map _ fun ⟨l, o⟩ => ⟨h.keys, h.held, ?_, h.answers, new ?_, h.count, h.limit⟩
      · cases o <;> simp [Wire.note, h.sessions, hk, e]
      · cases o <;> simp
  · have lim' : c.altered + (c.alters j resp).toNat ≤ m := by
      cases e : c.alters j resp
      exacts [h.limit, hq j resp rfl e]
    have same : Wired m (c.note (R := fun _ => A) (Leak := Leak) (.cli (.finish j resp) : Call free) ([], none)) s :=
      ⟨h.keys, h.held, h.sessions, h.answers, fun j e x y => h.fresh j e x fun z => y (.tail _ z),
        h.count.imp_right (·.trans le_self_add), lim'⟩
    split
    swap; · exact same
    split; · exact same
    rename_i e ck st he _ _
    replace he := Option.join_eq_some_iff.1 he
    have ss : c.sessions = (s.f.sessions.set j (some { e with isOpen := false })).map
        (·.map fun e => (e.ref, e.tag, e.req)) := by
      rw [h.sessions, List.map_set]
      refine (List.set_getElem_self (i := j) (by simpa using (List.getElem?_eq_some_iff.1 he).1)).symm.trans ?_
      simp [(List.getElem?_eq_some_iff.1 he).2]
    have fr : ∀ j' e', (s.f.sessions.set j (some { e with isOpen := false }))[j']? = some (some e') →
        j' ∉ j :: c.done → e'.isOpen := fun j' e' x y => by
      rw [List.mem_cons, not_or] at y
      exact h.fresh j' e' (by rwa [List.getElem?_set_ne (Ne.symm y.1)] at x) y.2
    refine .bind _ fun ⟨⟨l, d⟩, st'⟩ => ?_
    dsimp only
    split
    swap
    · exact ⟨h.keys, h.held, ss, h.answers, fr, h.count.imp .inl (·.trans le_self_add), lim'⟩
    rename_i d
    refine .bind _ fun ys => ?_
    have : ∀ (f : Fn) (pre e resp ls), ∃ tk, (f.settle pre v e resp ls).elim f Prod.snd =
        { f with tickets := tk } := fun f pre e resp ls => by
      cases hg : f.settle pre v e resp ls
      exacts [⟨_, rfl⟩, ⟨_, settle_eq hg⟩]
    obtain ⟨tk, ht⟩ := this { s.f with sessions := s.f.sessions.set j (some { e with isOpen := false }) }
      S.reqId e resp (some (d.map fun d => P.label (P.dev d)))
    refine ⟨h.keys.trans (congrArg Fn.keys ht).symm, h.held, 
      ss.trans (congrArg (fun g => g.sessions.map (·.map fun e => (e.ref, e.tag, e.req))) ht).symm,
      h.answers.trans (congrArg Fn.answers ht).symm, fun j' e' x => 
        fr j' e' ((congrArg (·.sessions[j']?) ht).symm.trans x),
      h.count.elim (fun o => .inl (.inl o)) fun o => ?_, lim'⟩
    dsimp only [Wire.note]
    split_ifs with w
    swap; · exact .inr (o.trans le_self_add)
    obtain ⟨ow, a, ha, ne⟩ := w
    cases al : c.alters j resp
    swap; · exact .inr (Nat.add_le_add_right o 1)
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ow
    have hi' : s.f.keys.idxOf? (some e.ref) = some i := hi
    simp [Wire.alters, h.sessions, he, h.keys, hi', h.answers] at al
    refine .inl (.inr ⟨⟨h.fresh j e he al.1, i, hi, al.2⟩, fun x => ?_⟩)
    have : P.label (P.dev a) ∈ e.inputs.map fun _ => none := Option.some.inj x ▸ List.mem_map_of_mem ha
    simp [Shape.label, ne] at this

theorem mauled_sealed [Fintype O] [Nonempty O] (Z : Env (Rom Q A) free Leak α) :
    ∀ x ∈ (hybA U bytes v lim (sealed m Z)).support, x.1.1.2.flags.odd ∨ x.1.1.2.mauled ≤ m := by
  have key : Given (LoadsRef P) (fun o => o.2.flags.odd ∨ o.2.mauled ≤ m) (hyb U bytes v lim (sealed m Z)) := by
    rw [hyb, sealed, sim_map, wrap_eq, sim_sim]
    refine Given.map' (Given.map' (p := fun o : (α × Wire) × Hyb C => Wired m o.1.2 o.2) (Given.sim (fun s : Wire × Hyb C => Wired m s.1 s.2) ?_ Z
      ⟨rfl, rfl, rfl, rfl, by simp, .inr le_rfl, Nat.zero_le _⟩) fun _ e => e) fun o e =>
        e.count.imp_right (·.trans e.limit)
    rintro ((e | q) | q) ⟨c, s⟩ h
    · exact e.elim
    · exact Given.map' (p := fun o : A × Wire × Hyb C => Wired m o.2.1 o.2.2) (Given.then'
        (p := fun o : (A × Wire) × Hyb C => Wired m o.1.2 o.2) (k := fun o => .pure ((o.1, c), o.2))
        (wired_hash h q) fun _ e => e) fun _ e => e
    have go : (∀ j r, q = .cli (.finish j r) → c.alters j r → c.altered < m) →
        Given (LoadsRef P) (fun o : (q.Ans _ Leak × Wire) × Hyb C => Wired m o.1.2 o.2)
          (hybCall U bytes v lim q s >>= fun o => .pure ((o.1, c.note q o.1), o.2)) :=
      fun hq => (wired_call h q hq).then' fun _ e => e
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨j, r⟩
    case cli.finish =>
      simp only [wrapH, Wire.step]
      split
      · exact h
      · rename_i n
        exact Given.map' (go fun _ _ e a => by cases e; exact not_le.1 fun l => n ⟨a, l⟩) fun _ e => e
    all_goals exact Given.map' (go nofun) fun _ e => e
  intro x hx
  rw [hybA, rom_run_hon] at hx
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  exact (((key.leaves loads_close _).of_sim _ _).of_subst _).run _ _ o ho

theorem seeing_sealed {Q R Leak'} {M : Model Q R} {free} (f : Leak → Leak') (E : Env M free Leak' α) :
    seeing (Call.relabel f) (sealed m E) = sealed m (seeing (Call.relabel f) E) := by
  simp only [sealed, seeing_map]
  refine congrArg _ (seeing_wrap_of _ _ (fun q c => ?_) ..)
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  case cli.finish => simp only [Wire.step]; split <;> rfl
  all_goals rfl

theorem within_sealed {M : Model Bytes (Bridge.RB Bytes Block)} {free} {E : Env M free Leak α} {n g}
    (w : Within E Call.srvCalls Call.cliCalls n) (hg : Calls E Call.wHash g) :
    Within (sealed m E) Call.srvCalls Call.cliCalls n ∧ Calls (sealed m E) Call.wHash g := by
  have k : ∀ {w : Call free → ℕ} {a}, Calls E w a → Calls (sealed m E) w a := fun {w a} h =>
    (Calls.wrap (fun q s => by
      unfold Wire.step; split
      · split; exacts [.pure .., (Calls.call ..).map _]
      · exact (Calls.call ..).map _) h _).map _
  have hh : Model.Hashes (sealed m E) (n.hash + 0) :=
    (Hashes.wrap (fun q s => by
      unfold Wire.step; split
      · split; exacts [.pure .., (Hashes.call ..).map _]
      · exact (Hashes.call ..).map _) w.hash (Calls.zero E) _).map _
  exact ⟨⟨hh, k w.key, k w.upkeep, k w.eval, k w.value, k w.check, k w.session, k w.close, k w.load,
    k w.start, k w.finish⟩, k hg⟩

end Final.Uc
end Sylvanite
