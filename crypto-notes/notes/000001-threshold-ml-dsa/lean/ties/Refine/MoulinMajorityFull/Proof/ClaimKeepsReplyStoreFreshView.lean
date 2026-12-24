import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRelay
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordDigest
open Shared.Gauss MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull.OneName
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.Byte
variable {G : Setup} {X : Tables} {H H' : List Point}

def hashPt (w : String) (parts : List Bytes) : Point := .inr (.hash (encode (label w :: parts)))
def Clean (X : Tables) (H : List Point) : Prop := ∀ y y', (Sum.inr (Fun.hash y) : Point) ∈ H →
  (Sum.inr (Fun.hash y') : Point) ∈ H → X.fn (.hash y) = X.fn (.hash y') → y = y'
theorem clean_nil : Clean X [] := fun _ _ m => by cases m
theorem Clean.step {hist asked : List Point} (h : Clean X hist) (hc : ¬ Collides X hist asked) : Clean X (hist ++ asked) := by
  intro y y' m m' e
  rcases List.mem_append.1 m with a | a
  · rcases List.mem_append.1 m' with a' | a'
    · exact h y y' a a' e
    · exact (hash_apart hc a' m e.symm).symm
  · exact hash_apart hc a m' e
theorem Clean.input (h : Clean X H) {w w' : String} {p p' : List Bytes} (m : hashPt w p ∈ H) (m' : hashPt w' p' ∈ H)
    (e : hashAtX X w p = hashAtX X w' p') : encode (label w :: p) = encode (label w' :: p') :=
  h _ _ m m' (List.ofFn_injective e)

theorem encode_one_inj {c c' : Bytes} (e : encode [c] = encode [c']) : c = c' := by
  have mono {a b : ℕ} (u : a ≤ b) : lenBytes a ≤ lenBytes b := by
    unfold lenBytes
    have : (8 * a).log2 ≤ (8 * b).log2 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    omega
  have len := congrArg List.length e
  simp only [encode_cons, encode_nil, List.length_append, List.length_cons, List.length_reverse, le_length, List.length_nil] at len
  have : c.length = c'.length := by
    rcases Nat.lt_trichotomy c.length c'.length with u | u | u
    · have := mono u.le; omega
    · exact u
    · have := mono u.le; omega
  simpa using Code.encode_inj_of_lengths (p := [c]) (q := [c']) (by simp [this]) e
theorem hashAtX_length (w : String) (p : List Bytes) : (hashAtX X w p).length = 64 := by simp [hashAtX]
theorem view_inputs {d d' c c' : Bytes} (u : d.length = 64) (u' : d'.length = 64)
    (e : encode [label "view", d, c] = encode [label "view", d', c']) : d = d' ∧ c = c' := by
  obtain ⟨e1, e2⟩ := encode_head (by omega) (by omega) (encode_head label_short label_short e).2
  exact ⟨e1, encode_one_inj e2⟩

def sidIn (parts : List Bytes) (c : Bytes) : List Bytes := parts ++ pieces (.replicate (c.length / 64) 64) c
inductive Views (X : Tables) (H : List Point) (parts : List Bytes) : List Bytes → Bytes → Prop
  | first (c) : hashPt "rid" (sidIn parts c) ∈ H → hashPt "view" [hashAtX X "rid" (sidIn parts c), c] ∈ H →
      Views X H parts [c] (hashAtX X "view" [hashAtX X "rid" (sidIn parts c), c])
  | next (cs dg c) : Views X H parts cs dg → hashPt "view" [dg, c] ∈ H → Views X H parts (cs ++ [c]) (hashAtX X "view" [dg, c])
theorem Views.mono {p cs dg} (u : Views X H p cs dg) (s : H ⊆ H') : Views X H' p cs dg := by
  induction u with
  | first c m m' => exact .first c (s m) (s m')
  | next cs dg c _ m ih => exact .next cs dg c ih (s m)
theorem Views.last {p cs dg} (u : Views X H p cs dg) : ∃ d c, hashPt "view" [d, c] ∈ H ∧ dg = hashAtX X "view" [d, c] := by
  cases u with
  | first c _ m => exact ⟨_, _, m, rfl⟩
  | next cs dg c _ m => exact ⟨_, _, m, rfl⟩
theorem Views.length {p cs dg} (u : Views X H p cs dg) : dg.length = 64 := by
  obtain ⟨_, _, -, rfl⟩ := u.last; exact hashAtX_length ..
theorem Views.inj (h : Clean X H) {p p' cs cs' dg dg'} (u : Views X H p cs dg) (u' : Views X H p' cs' dg') (e : dg = dg') :
    encode p = encode p' ∧ cs = cs' := by
  have apart : label "rid" ≠ label "view" := by decide
  have mixed {q c d} {qs : List Bytes × List Bytes} (m : hashPt "rid" (sidIn q c) ∈ H) (v : Views X H qs.1 qs.2 d)
      (e : hashAtX X "rid" (sidIn q c) = d) : False := by
    obtain ⟨d', c', m', rfl⟩ := v.last
    exact apart (encode_head label_short label_short (h.input m m' e)).1
  induction u generalizing cs' dg' with
  | first c m₁ m₂ => cases u' with
    | first c' m₁' m₂' =>
      obtain ⟨e1, rfl⟩ := view_inputs (hashAtX_length ..) (hashAtX_length ..) (h.input m₂ m₂' e)
      have e2 := (encode_head label_short label_short (h.input m₁ m₁' e1)).2
      simp only [sidIn, encode_form, List.flatMap_append] at e2
      exact ⟨by rw [encode_form, encode_form]; exact List.append_cancel_right e2, rfl⟩
    | next cs' d' c' v m' =>
      exact (mixed (qs := (p', cs')) m₁ v (view_inputs (hashAtX_length ..) v.length (h.input m₂ m' e)).1).elim
  | next cs d c v m ih => cases u' with
    | first c' m₁' m₂' =>
      exact (mixed (qs := (p, cs)) m₁' v (view_inputs v.length (hashAtX_length ..) (h.input m m₂' e)).1.symm).elim
    | next cs' d' c' v' m' =>
      obtain ⟨e1, rfl⟩ := view_inputs v.length v'.length (h.input m m' e)
      obtain ⟨e2, rfl⟩ := ih v' e1
      exact ⟨e2, rfl⟩

def fitLink (j : Party G) (n : ℕ) : Link G :=
  { party := j, task := .keygen (G.committee j), parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n }
def fitAt (j : Party G) (n : ℕ) (c p : Bytes) : ℕ → Vals := let t : MoulinMajority.Task G := .keygen (G.committee j)
  (((fitLink j n).cut c p).bind fun x => fit G.point t.parties t.f ((fitLink j n).common x { pk := fun _ => [] } 0 c).list).getD 0
theorem fitted_fitAt (τ : Trace G) (c p : Bytes) : τ.fitted c p = fitAt τ.party τ.n c p := rfl
theorem cut_fitLink {l : Link G} (t : l.task = .keygen (G.committee l.party)) (z : l.attempts = 0) (c p : Bytes) :
    l.cut c p = (fitLink l.party l.n).cut c p := by
  unfold Link.cut Link.fields fitLink; simp only [t, z, if_true]
def FitOf (G : Setup) (ρ n : ℕ) (c : Bytes) (v : ℕ → Vals) : Prop :=
  ∃ (j : Party G) (p : Bytes), G.committee j = ρ ∧ ((fitLink j n).cut c p).isSome ∧ v = fitAt j n c p
theorem FitOf.unique {ρ n : ℕ} {c : Bytes} {v v' : ℕ → Vals} (u : FitOf G ρ n c v) (u' : FitOf G ρ n c v') : v = v' := by
  obtain ⟨j, p, e, s, rfl⟩ := u
  obtain ⟨j', p', e', s', rfl⟩ := u'
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 s'
  have cs : x.cs = x'.cs := by
    unfold Link.cut Link.fields fitLink at hx hx'
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, e, e'] at hx hx'
    obtain ⟨a, u, -, -, rfl⟩ := hx
    obtain ⟨b, u', -, -, rfl⟩ := hx'
    obtain rfl := Option.some.inj (u.symm.trans u')
    rfl
  unfold fitAt
  simp only [hx, hx', Option.bind_some]
  simp only [fitLink, Link.common, Cut.listed, cs, e, e']

def keyPoint (X : Tables) (rho : Key) (T : Vec 6 Fq) : Point := hashPt "key" [List.ofFn rho, packT T, X.imageOf rho T]
def Names (X : Tables) (H : List Point) (parts : List Bytes) (makes : Bool) (new old : Bytes) (rho : Key) (T : Vec 6 Fq) : Prop :=
  decodeParts (encode parts) = some parts ∧ ∃ (v : Bytes) (kind : Fin 256) (K roster sts : Bytes) (more : List Bytes),
    parts = v :: [kind] :: K :: roster :: sts :: old :: more ∧ makes = decide (kind = 1) ∧
    new = (if kind = 3 then more.headD [] else roster) ∧ (kind ≠ 1 → keyPoint X rho T ∈ H ∧ more.getLast? = some (X.keyHash rho T))
theorem Names.mono {parts makes new old rho T} (u : Names X H parts makes new old rho T) (s : H ⊆ H') :
    Names X H' parts makes new old rho T :=
  let ⟨a, v, kind, K, roster, sts, more, b, c, d, e⟩ := u
  ⟨a, v, kind, K, roster, sts, more, b, c, d, fun n => ⟨s (e n).1, (e n).2⟩⟩
def RhoOf (G : Setup) (ρ : ℕ) (cs : List Bytes) (rho : Key) : Prop :=
  ∃ v, FitOf G ρ 24 (cs.getD 24 []) v ∧ rho = rhoOf fun l => (v 0 l).1
def TOf (G : Setup) (ρ : ℕ) (cs : List Bytes) (T : Vec 6 Fq) : Prop :=
  ∃ v, FitOf G ρ 26 (cs.getD 26 []) v ∧ T = Moulin.Proof.reduced fun c => (v (c % (G.f ρ + 1)) (c / (G.f ρ + 1))).1
def Reported (X : Tables) (H : List Point) (y : Party G × Report) : Prop := ∃ parts cs makes,
  Names X H parts makes y.2.committee y.2.origin y.2.rho y.2.t ∧ Views X H parts cs y.2.name ∧
    (makes = true → RhoOf G (G.committee y.1) cs y.2.rho ∧ TOf G (G.committee y.1) cs y.2.t)
theorem Reported.mono {y : Party G × Report} (u : Reported X H y) (s : H ⊆ H') : Reported X H' y :=
  let ⟨p, cs, m, a, b, c⟩ := u; ⟨p, cs, m, a.mono s, b.mono s, c⟩
theorem Reported.same (h : Clean X H) {y y' : Party G × Report} (u : Reported X H y) (u' : Reported X H y')
    (hn : y.2.name = y'.2.name) (hh : y.2.committee = y'.2.committee → G.committee y.1 = G.committee y'.1) : y.2 = y'.2 := by
  obtain ⟨p, cs, mk, ⟨d, v, kind, K, ro, sts, more, e, em, en, ek⟩, vw, key⟩ := u
  obtain ⟨p', cs', mk', ⟨d', v', kind', K', ro', sts', more', e', em', en', ek'⟩, vw', key'⟩ := u'
  obtain ⟨ep, rfl⟩ := vw.inj h vw' hn
  obtain rfl : p = p' := Option.some.inj (d.symm.trans (ep ▸ d'))
  rw [e] at e'
  simp only [List.cons.injEq, and_true] at e'
  obtain ⟨-, rfl, -, rfl, -, eo, rfl⟩ := e'
  have er : y.2.committee = y'.2.committee := en.trans en'.symm
  have k : y.2.rho = y'.2.rho ∧ y.2.t = y'.2.t := by
    by_cases k1 : kind = 1
    · obtain ⟨⟨a, fa, ra⟩, b, fb, tb⟩ := key (by simp [em, k1])
      obtain ⟨⟨a', fa', ra'⟩, b', fb', tb'⟩ := key' (by simp [em', k1])
      rw [← hh er] at fa' fb' tb'
      rw [ra, ra', tb, tb', fa.unique fa', fb.unique fb']
      exact ⟨rfl, rfl⟩
    · have := h.input (ek k1).1 (ek' k1).1 (Option.some.inj ((ek k1).2.symm.trans (ek' k1).2))
      have hl := Code.encode_inj_of_lengths (by simp only [List.map_cons, List.map_nil, packT_length, List.length_ofFn,
        Tables.imageOf, Tables.hashed]) this
      simp only [List.cons.injEq] at hl
      exact ⟨List.ofFn_injective hl.2.1, packT_inj hl.2.2.1⟩
  obtain ⟨j, r⟩ := y
  obtain ⟨j', r'⟩ := y'
  cases r; cases r'
  simp only at hn er eo k
  simp only [Report.mk.injEq]
  exact ⟨er, hn, k.1, k.2, eo⟩
theorem Names.makes {parts new old rho T rho' T'} (u : Names X H parts true new old rho T) : Names X H parts true new old rho' T' :=
  let ⟨a, v, kind, K, roster, sts, more, b, c, d, _⟩ := u
  ⟨a, v, kind, K, roster, sts, more, b, c, d, fun n => absurd (of_decide_eq_true c.symm) n⟩

structure Traced (X : Tables) (H : List Point) (ws : Wires G) (c : ℕ) (τ : Trace G) : Prop where
  names : Names X H τ.parts τ.makes τ.new τ.r.name τ.r.rho τ.r.t
  views : τ.n ≠ 0 → ∃ cs, cs.length = τ.n ∧ Views X H τ.parts cs τ.digest ∧
    (τ.makes = true → 25 ≤ τ.n → (∃ l, ws.links[c]? = some l ∧ l.isOpen = true) → RhoOf G (G.committee τ.party) cs τ.r.rho)
  link : τ.makes = true → ∀ l, ws.links[c]? = some l → l.isOpen = true →
    l.task = .keygen (G.committee τ.party) ∧ l.party = τ.party ∧ l.attempts = 0 ∧ l.n = τ.n
structure Named (X : Tables) (H : List Point) (d : Hosts G) (ws : Wires G) : Prop where
  len : d.traces.length = ws.links.length
  traces : ∀ c τ, d.traces[c]? = some τ → τ.joins = true → Traced X H ws c τ
  disk : ∀ y ∈ d.disk, Reported X H y
end Refine.MoulinMajorityFull.OneName
namespace Refine.MoulinMajorityFull
variable {G : Setup} {α β : Type} {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool}
structure NamesSeen (X : Tables) (hist : List Point) (t : Beside k N fin out last) : Prop where
  clean : OneName.Clean X hist
  named : OneName.Named X hist t.held t.wires
end Refine.MoulinMajorityFull
