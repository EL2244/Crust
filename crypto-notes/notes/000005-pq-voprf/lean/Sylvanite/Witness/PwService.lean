import Sylvanite.Witness.Passwords.HardenWeak
import Sylvanite.Spec.Passwords.HardenNames
/-! The games against a malicious service can be lost. Names, verdicts and data keys show on the toy scheme under a weak
hash function, and one record opens twice. Under any hash function that keeps the two values apart, names show when the
decoy secret is known, tried passwords when requests show the input, and the password when refusals depend on it. -/
namespace Sylvanite.Pw.Harden
open Final Final.Model Recover
set_option maxRecDepth 8000
variable {shw : Bool} {f : Bytes → Block} {hard : Stretch → Bytes → Bytes → Bytes}

/-- The hash function computes `φ` of label and fields. -/
def Computes (φ : Bytes → List Bytes → Bytes) (f : Bytes → Block) : Prop :=
  ∀ n ≤ 136, ∀ l fs, hashF (fun s => f (domain ++ s)) n l fs = Recover.norm n (φ (str l) fs)

theorem exists_computes (φ) : ∃ f, Computes φ f := by
  classical
  have : ∀ x : Bytes, ∃ b, first 136 b = Recover.norm 136 x := fun x => by
    have := mem_bytes.2 (length_norm 136 x)
    rw [← map_first le_rfl, PMF.mem_support_map_iff] at this
    exact this.imp fun _ => And.right
  choose blk hb using this
  refine ⟨fun s => blk (if h : ∃ p : String × List Bytes, s.drop domain.length = frame p.1 p.2 then φ (str h.choose.1) h.choose.2 else []),
    fun n hn l fs => ?_⟩
  have h : ∃ p : String × List Bytes, frame l fs = frame p.1 p.2 := ⟨(l, fs), rfl⟩
  simp only [hashF, List.drop_left]
  rw [dif_pos h, ← (frame_inj h.choose_spec).1, ← (frame_inj h.choose_spec).2]
  have e := congrArg (List.take n) (hb (φ (str l) fs))
  rw [first, List.take_take, min_eq_left hn] at e
  rw [first, e, Recover.norm, Recover.norm, ← List.map_take, List.take_range, min_eq_left hn]

abbrev G (f : Bytes → Block) : Bytes → Block := fun s => f (domain ++ s)
abbrev inp (f : Bytes → Block) (w : Bytes) : Bytes := hashF (G f) num(digestBytes) "input" [w]
abbrev P (shw f hard) := Toy shw some f hard
abbrev sh (shw f hard) := shOf (toyW shw f hard)
def cfgD (d : Bytes) : Cfg := { cfg₀ with decoy := d }
/-- The envelope in the record that an enrolment on the response `[0]` stores. -/
noncomputable def sealedBy (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes) (h a w k n : Bytes) : Bytes :=
  encloseF (G f) (rwF (G f) hard costs [] (tagOf h) (inp f w) [0]) (ctx a) k n

variable {s : Shop Unit Unit} {d : Bytes} (ld : d.length = 32) (ks : s.keys = [([], ())])
include ld ks

theorem unknown_toy (a w) : Always (P shw f hard) (fun o => (o.1.toOption.getD []).take 32 = hashF (G f) 32 "decoy handle" [d, a])
    (Shop.step (sh shw f hard) (.verify (cfgD d) a w none) s) := by
  refine (begin_toy ld ks (Φ := fun o => o.1.take 32 = hashF (G f) 32 "decoy handle" [d, a]) ?_).mono (by rintro _ ⟨_, e, rfl⟩; exact e)
  refine Ok.bind (Φ := fun o => o.1.take 32 = hashF (G f) 32 "decoy handle" [d, a]) ?_ fun _ e => .pure e
  refine .step (toy_base.hash ..) (.step (.pure rfl) (.step (toy_base.hash ..) ?_))
  have l : (hashF (G f) 32 "decoy handle" [d, a]).length = 32 := length_hashF _ (by decide) ..
  refine Ok.bind (to_toy (start_ok (by decide) () a _ (r := (web₀ [] ()).blank _) rfl l)) ?_
  rintro _ ⟨req, _, -, rfl⟩
  exact .pure (by rw [msgOf, List.append_assoc]; exact List.take_left' l)

theorem enrol_any (a w) {k : Bytes} (lk : k.length = 32) : Always (P shw f hard) (fun o => ∃ h e : Bytes, h.length = 32 ∧
      o.2 = { s with jobs := s.jobs ++ [some ⟨⟨a, inp f w, tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, w, .inl k⟩] })
      (Shop.step (sh shw f hard) (.enrol (cfgD d) a w k) s) := by
  refine (begin_toy ld ks (Φ := fun o => ∃ h e : Bytes, h.length = 32 ∧
    o.2 = ⟨⟨a, inp f w, tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, w, .inl k⟩) ?_).mono ?_
  · refine .step (.check (by simp [lk])) (Ok.bind (to_toy (enrol_first (by decide) rfl () a w k)) ?_)
    rintro ⟨_, _, _⟩ ⟨⟨_, h, _, e⟩, _, _, rfl, l, ⟨rfl, rfl⟩, ⟨rfl, -⟩, ⟨⟩⟩
    exact .pure ⟨h, e, l, rfl⟩
  · rintro _ ⟨⟨_, _⟩, ⟨h, e, l, rfl⟩, rfl⟩
    exact ⟨h, e, l, rfl⟩

theorem check_any (a w) {h e : Bytes} (l : h.length = 32) (le : e.length = num(64 + digestBytes)) :
    Always (P shw f hard) (fun o => o = (.ok (msgOf [] h (reqOf shw (inp f w))), { s with jobs := s.jobs ++
      [some ⟨⟨a, inp f w, tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, w, .inr (some (recOf [] h e), false)⟩] }))
      (Shop.step (sh shw f hard) (.verify (cfgD d) a w (some (recOf [] h e))) s) := by
  refine (begin_toy ld ks (Φ := (· = (msgOf [] h (reqOf shw (inp f w)),
    ⟨⟨a, inp f w, tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, w, .inr (some (recOf [] h e), false)⟩))) ?_).mono (by rintro _ ⟨_, rfl, rfl⟩; rfl)
  have B := @toy_base shw some f hard
  refine Ok.bind (Φ := (· = (msgOf [] h (reqOf shw (inp f w)), ⟨a, inp f w, tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, false))) ?_
    (by rintro _ rfl; exact .pure rfl)
  refine .step (B.hash ..) (.step (.lift (read_rec (by decide) l le)) (.step (B.hash ..) ?_))
  refine Ok.bind (to_toy (start_ok (by decide) () a _ (r := ⟨[], h, costs, e⟩) rfl l)) ?_
  rintro _ ⟨req, _, ⟨rfl, -⟩, rfl⟩
  exact .pure rfl

omit ld ks

theorem store_any {j a w h e k} (lk : k.length = 32)
    (hj : s.jobs[j]?.join = some ⟨⟨a, inp f w, tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, w, .inl k⟩) :
    Always (P shw f hard) (fun o => ∃ n : Bytes, n.length = 32 ∧ let r := recOf [] h (sealedBy f hard h a w k n)
      o = (.ok r, { s with jobs := s.jobs.set j none, log := ⟨r, tagOf h, a, w, k⟩ :: s.log }))
      (Shop.step (sh shw f hard) (.finish j [0]) s) := by
  simp only [Shop.step, hj]
  refine Always.bind (Ok.step (rw_toy rfl rfl) ((toy_base.enclose _ _ lk).bind (Ψ := fun r => ∃ n : Bytes, n.length = 32 ∧
    r = recOf [] h (sealedBy f hard h a w k n)) ?_)) ?_
  · rintro _ ⟨n, ln, rfl⟩
    exact (Ok.lift rfl).mono (by rintro _ rfl; exact ⟨n, ln, rfl⟩)
  · rintro _ ⟨_, rfl, n, ln, rfl⟩
    exact .pure _ ⟨n, ln, rfl⟩

/-- The last step of a check on the response `[c]`. -/
theorem close_any {j a w h e r} (c) 
    (hj : s.jobs[j]?.join = some ⟨⟨a, inp f w, tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, w, .inr (some r, false)⟩) :
    Always (P shw f hard) (fun o => o.1 = discloseF (G f) (rwF (G f) hard costs [] (tagOf h) (inp f w) [c]) (ctx a) e ∧
      ∀ k, o.1 = .ok k → o.2.log = ⟨r, tagOf h, a, w, k⟩ :: s.log)
      (Shop.step (sh shw f hard) (.finish j [c]) s) := by
  simp only [Shop.step, hj]
  refine Always.bind (verified_toy (rw_toy rfl rfl)) ?_
  rintro _ rfl
  refine .pure _ ?_
  simp only [toyW]
  cases discloseF (fun s => f (domain ++ s)) (rwF (fun s => f (domain ++ s)) hard costs [] (tagOf h) (inp f w) [c]) (ctx a) e
  · exact ⟨rfl, nofun⟩
  · exact ⟨rfl, by rintro _ ⟨⟩; rfl⟩

/-! ### Left or right -/

abbrev Ploy := Script Unit Unit Unit Blind Blind.Ans
def ask (q : Blind) : Ploy q.Ans := Script.op q
/-- The service names the bit. -/
def Names (shw : Bool) (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes) (g : Bool → Game Blind Blind.Ans Bool) (c : Ploy Bool) : Prop := ∀ b,
  (g b).play (toy shw some) hard (Script.adv (toy shw some) hard (M := fixed (R := H) f) c) = PMF.pure b

def loaded (d : Bytes) : Back Unit Unit := { decoy := d, shop := { keys := [([], ())] } }

theorem asks {b q} {s : Back Unit Unit} (Ψ : Blind.Ans q × Back Unit Unit → Prop)
    (h : Always (P shw f hard) Ψ (Back.step (sh shw f hard) b q s)) :
    Runs (oblivious (sh shw f hard) b) (P shw f hard) (fun a t => Ψ (a, t)) (ask q) s := Runs.step (g := oblivious (sh shw f hard) b) h

theorem names_of {c : Ploy Bool} (h : ∀ b d, d.length = 32 →
    Runs (oblivious (sh shw f hard) b) (P shw f hard) (fun a _ => a = b) c (loaded d)) :
    Names shw f hard (oblivious (sh shw f hard)) (ask (.load [] []) >>= fun _ => c) := fun b => by
  refine play_pure (toy_obeys _ _ _ _) (I := fun s => ∃ d : Bytes, d.length = 32 ∧ s = ({ decoy := d } : Back Unit Unit))
    (.query _ _ fun d l => .pure _ ⟨d, l, rfl⟩) ?_
  rintro _ ⟨d, ld, rfl⟩
  refine (Runs.step (Ψ := (· = (true, loaded d))) (Always.bind load_toy (by rintro _ rfl; exact .pure _ rfl))).bind ?_
  rintro _ _ ⟨⟩
  exact h b d ld

/-- One check of an unknown name; the handle is compared with `t`. -/
def sounding (a : Bytes × Bytes) (t : Bytes) : Ploy Bool :=
  ask (.verify cfg₀ (.inr a) ([], [])) >>= fun m => pure (decide ((m.toOption.getD []).take 32 = t))

theorem unknown_back {b d a} (ld : d.length = 32) : Always (P shw f hard)
    (fun o => (o.1.toOption.getD []).take 32 = hashF (G f) 32 "decoy handle" [d, Back.pick b a])
    (Back.step (sh shw f hard) b (.verify cfg₀ (.inr a) ([], [])) (loaded d)) := by
  simp only [Back.step]
  erw [if_neg (by simp [loaded])]
  exact Always.bind (unknown_toy (s := (loaded d).shop) ld rfl _ _) fun _ e => .pure _ e

theorem sounds {b d a t} (ld : d.length = 32) (e₁ : hashF (G f) 32 "decoy handle" [d, a.2] = t)
    (e₀ : hashF (G f) 32 "decoy handle" [d, a.1] ≠ t) :
    Runs (oblivious (sh shw f hard) b) (P shw f hard) (fun x _ => x = b) (sounding a t) (loaded d) := by
  refine (asks (q := .verify cfg₀ (.inr a) ([], []))
    (fun o => (o.1.toOption.getD []).take 32 = hashF (G f) 32 "decoy handle" [d, Back.pick b a]) (unknown_back ld)).bind fun m _ e => .pure ?_
  rw [e]
  cases b <;> simp [Back.pick, e₀, e₁]

/-- Names. If the handle of an unknown name does not depend on the decoy secret, the service tells the names apart. -/
theorem name_shows : ∃ f t, Names false f hard (oblivious (sh false f hard)) (ask (.load [] []) >>= fun _ => sounding ([0], [1]) t) := by
  obtain ⟨f, h⟩ := exists_computes fun _ fs => fs.getD 1 []
  exact ⟨f, Recover.norm 32 [1], names_of fun b d ld => sounds ld (h _ (by decide) ..) (by rw [h _ (by decide)]; change Recover.norm 32 [0] ≠ _; decide)⟩

/-- A known decoy secret shows unknown names under every hash function that gives them two handles: `Unveiled` needs its
condition on names. -/
theorem rename_shows {d a} (ld : d.length = 32) (ne : hashF (G f) 32 "decoy handle" [d, a.1] ≠ hashF (G f) 32 "decoy handle" [d, a.2]) :
    Names false f hard (unveiled (sh false f hard) d) (ask (.load [] []) >>= fun _ => sounding a (hashF (G f) 32 "decoy handle" [d, a.2])) := fun b => by
  refine play_pure (toy_obeys _ _ _ _) (I := (· = ({ decoy := d } : Back Unit Unit))) (.pure _ rfl) ?_
  rintro _ rfl
  refine (Runs.step (Ψ := (· = (true, loaded d))) (Always.bind load_toy (by rintro _ rfl; exact .pure _ rfl))).bind ?_
  rintro _ _ ⟨⟩
  refine (Runs.step (g := unveiled (sh false f hard) d b) (q := .verify cfg₀ (.inr a) ([], [])) (Ψ := fun o : _ × Back Unit Unit =>
    (o.1.toOption.getD []).take 32 = hashF (G f) 32 "decoy handle" [d, Back.pick b a]) (s := loaded d) ?_).bind fun m _ e => .pure ?_
  · exact unknown_back (a := a) (b := b) ld
  change decide (_ = _) = b
  rw [e]
  cases b <;> simp [Back.pick, ne]

/-- An enrolment that is answered with `[0]`, and a check on its record. -/
def tried (w k v : Bytes × Bytes) (rest : Except Err Bytes → Ploy Bool) : Ploy Bool :=
  ask (.enrol cfg₀ ([], []) w k) >>= fun _ => ask (.finish 0 [0]) >>= fun _ => ask (.verify cfg₀ (.inl 0) v) >>= rest

theorem tries {b d w k v rest} (ld : d.length = 32) (l₁ : k.1.length = 32) (l₂ : k.2.length = 32) (ok : (v.1 = w.1) = (v.2 = w.2))
    (next : ∀ (h n : Bytes) (s : Back Unit Unit), h.length = 32 → n.length = 32 →
      let e := sealedBy f hard h [] (Back.pick b w) (Back.pick b k) n
      s.shop.jobs[1]?.join = some ⟨⟨[], inp f (Back.pick b v), tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, Back.pick b v,
        .inr (some (recOf [] h e), false)⟩ →
      Runs (oblivious (sh shw f hard) b) (P shw f hard) (fun x _ => x = b) (rest (.ok (msgOf [] h (reqOf shw (inp f (Back.pick b v)))))) s) :
    Runs (oblivious (sh shw f hard) b) (P shw f hard) (fun x _ => x = b) (tried w k v rest) (loaded d) := by
  have lk : (Back.pick b k).length = 32 := by cases b <;> assumption
  have nil : Back.pick b (([], []) : Bytes × Bytes) = [] := by cases b <;> rfl
  refine (asks (fun o => ∃ h e : Bytes, h.length = 32 ∧ o.2 = ({ decoy := d, jobs := [((([], []), w), true)], shop :=
    { keys := [([], ())], jobs := [some ⟨⟨[], inp f (Back.pick b w), tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, Back.pick b w, .inl (Back.pick b k)⟩] } } :
      Back Unit Unit)) ?_).bind ?_
  · simp only [Back.step]
    erw [if_neg (by simp [l₁, l₂]), nil]
    refine Always.bind (enrol_any (s := (loaded d).shop) ld rfl _ _ lk) ?_
    rintro ⟨_, _⟩ ⟨h, e, l, rfl⟩
    exact .pure _ ⟨h, e, l, rfl⟩
  rintro _ _ ⟨h, e, l, rfl⟩
  refine (asks (fun o => ∃ n : Bytes, n.length = 32 ∧ o.2.decoy = d ∧ o.2.shop.keys = [([], ())] ∧ o.2.shop.jobs = [none] ∧
    o.2.stored = [(recOf [] h (sealedBy f hard h [] (Back.pick b w) (Back.pick b k) n), ([], []), w)]) ?_).bind ?_
  · refine Always.bind (store_any lk rfl) ?_
    rintro _ ⟨n, ln, rfl⟩
    exact .pure _ ⟨n, ln, rfl, rfl, rfl, rfl⟩
  rintro _ ⟨⟨ks, js, _, _, _⟩, _, _, _, _, _⟩ ⟨n, ln, rfl, (rfl : ks = _), (rfl : js = _), rfl⟩
  refine (asks (q := .verify cfg₀ (.inl 0) v) (fun o => let e := sealedBy f hard h [] (Back.pick b w) (Back.pick b k) n
    o.1 = .ok (msgOf [] h (reqOf shw (inp f (Back.pick b v)))) ∧
    o.2.shop.jobs[1]?.join = some ⟨⟨[], inp f (Back.pick b v), tagOf h, ⟨[], h, costs, e⟩, [((), 1)]⟩, Back.pick b v,
        .inr (some (recOf [] h e), false)⟩) ?_).bind ?_
  · simp only [Back.step, List.getElem?_cons_zero]
    erw [if_neg (not_not.2 ok), nil]
    refine Always.bind (check_any ld rfl _ _ l (length_env lk ln)) ?_
    rintro _ rfl
    exact .pure _ ⟨rfl, rfl⟩
  rintro _ s ⟨rfl, j⟩
  exact next h n s l ln j

/-- Wrong passwords. If requests show the input, the service tells two wrong passwords apart. -/
theorem try_shows {v₀ v₁ : Bytes} (h₀ : v₀ ≠ []) (h₁ : v₁ ≠ []) (ne : inp f v₀ ≠ inp f v₁) :
    Names true f hard (oblivious (sh true f hard)) (ask (.load [] []) >>= fun _ => tried ([], []) (zeros, zeros) (v₀, v₁) fun m =>
      pure (decide ((m.toOption.getD []).drop 37 = inp f v₁))) :=
  names_of fun b d ld => tries ld rfl rfl (by simp [h₀, h₁]) fun h n s l _ _ => .pure <| by
    have (x : Bytes) : (msgOf [] h x).drop 37 = x := by
      change (h ++ [0] ++ (be32 _ ++ _)).drop 37 = _
      rw [← List.append_assoc, List.drop_left' (by simp [l])]
    simp only [Except.toOption, Option.getD_some, this, reqOf, if_true, norm_eq (length_hashF (G f) (show num(digestBytes) ≤ 136 by decide) ..)]
    cases b <;> simp [Back.pick, ne]

/-- The right password, a changed response, and the verdict. -/
def bent (w k : Bytes × Bytes) : Ploy Bool := tried w k w fun _ => ask (.finish 1 [1]) >>= fun r => pure r.isOk

theorem bends {w k} (l₁ : k.1.length = 32) (l₂ : k.2.length = 32)
    (e : ∀ b h n, n.length = 32 → (discloseF (G f) (rwF (G f) hard costs [] (tagOf h) (inp f (Back.pick b w)) [1]) (ctx [])
      (sealedBy f hard h [] (Back.pick b w) (Back.pick b k) n)).isOk = b) :
    Names false f hard (oblivious (sh false f hard)) (ask (.load [] []) >>= fun _ => bent w k) :=
  names_of fun b d ld => tries ld l₁ l₂ (by simp) fun h n s _ ln j => by
    refine (asks (q := .finish 1 [1]) (fun o => o.1.isOk = b) (Always.bind (close_any 1 j) fun o x => .pure _ ?_)).bind fun _ _ e => .pure e
    rw [← e b h n ln, ← x.1]
    obtain ⟨_ | _, _⟩ := o <;> rfl

theorem opens_iff {φ} (h : Computes φ f) {x x' c c' k n} (lk : k.length = 32) (ln : n.length = 32) :
    let head := n ++ maskF (G f) "envelope pad" [x', n] k
    (discloseF (G f) x c (encloseF (G f) x' c' k n)).isOk = decide (Recover.norm num(digestBytes) (φ (str "envelope tag") (x :: head :: c)) =
      Recover.norm num(digestBytes) (φ (str "envelope tag") (x' :: head :: c'))) := by
  intro head
  have l : head.length = 64 := by simp [head, lk, ln]
  have t : (encloseF (G f) x' c' k n).take 64 = head := List.take_left' l
  have r : (encloseF (G f) x' c' k n).drop 64 = _ := List.drop_left' l
  rw [discloseF, t, r, h _ (by decide), h _ (by decide)]
  simp only [length_env lk ln, true_and]
  split <;> simp_all [Except.isOk, Except.toBool, head]

/-- Verdicts. If a changed response is noticed for one password only, the verdict shows the password. -/
theorem verdict_shows : ∃ f, Names false f hard (oblivious (sh false f hard))
    (ask (.load [] []) >>= fun _ => bent ([0], [1]) (zeros, zeros)) := by
  obtain ⟨f, h⟩ := exists_computes fun l fs =>
    if l = str "rw" then (if (fs.getD 4 []).head? = some 0 then fs.getD 5 [] else []) else fs.headD []
  refine ⟨f, bends rfl rfl fun b t n ln => ?_⟩
  rw [sealedBy, opens_iff h (by cases b <;> rfl) ln]
  simp only [rwF, inp, h _ (show num(digestBytes) ≤ 136 by decide)]
  cases b <;> simp [Back.pick, show str "envelope tag" ≠ str "rw" by decide, show str "input" ≠ str "rw" by decide] <;> decide

/-- Data keys. If the tag of an envelope ignores its key for some data keys, the verdict shows the data key. -/
theorem key_shows : ∃ f, Names false f hard (oblivious (sh false f hard))
    (ask (.load [] []) >>= fun _ => bent ([], []) (zeros, ones)) := by
  obtain ⟨f, h⟩ := exists_computes fun l fs =>
    if l = str "rw" then fs.getD 5 [] else if l = str "envelope tag" then
      (if (fs.getD 1 []).drop 32 = zeros then fs.headD [] else []) else []
  refine ⟨f, bends rfl rfl fun b t n ln => ?_⟩
  have m (x) : maskF (G f) "envelope pad" [x, n] (Back.pick b (zeros, ones)) = Back.pick b (zeros, ones) := by
    have : (Back.pick b (zeros, ones)).length = 32 := by cases b <;> rfl
    simp only [maskF, padF, this, h _ le_rfl, show str "envelope pad" ≠ str "rw" by decide,
      show str "envelope pad" ≠ str "envelope tag" by decide, if_false]
    cases b <;> decide
  rw [sealedBy, opens_iff h (by cases b <;> rfl) ln, m]
  simp only [rwF, h _ (show num(digestBytes) ≤ 136 by decide)]
  cases b <;> simp [Back.pick, show str "envelope tag" ≠ str "rw" by decide, List.drop_left' ln, show ones ≠ zeros by decide] <;> decide

/-! ### A client whose refusals depend on the input -/

/-- Requests show nothing, and a changed response is refused for the input `x₀` only. -/
noncomputable def choosy (x₀ : Bytes) : Scheme Bytes H Unit :=
  { clear with
    St := Bytes
    blind := fun _ _ xs => pure ((), some ([], xs.headD []))
    finalize := fun x r => pure (((), if r ≠ [0] ∧ x = x₀ then none else some [[0]]), x) }

def Choosy (x₀ : Bytes) (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes) : ∀ q : Call Unit Bytes Unit, q.Ans → Prop
  | .block s, r => r = f (domain ++ s)
  | .rand n, r => r.length = n
  | .hard c a y, r => r = hard c a y
  | .oprf (.validate ..), r => r = some ()
  | .oprf (.blind _ _ x), r => r = some ([], x)
  | .oprf (.finalize x y), r => r = if y ≠ [0] ∧ x = x₀ then none else some [0]
  | _, _ => True

theorem choosy_obeys (x₀) : Obeys (choosy x₀) hard f (Choosy x₀ f hard) := by
  rintro (s | n | _ | (_ | _ | _ | _ | _ | ⟨x, y⟩)) l o ho
  case rand =>
    obtain ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 ho
    cases (PMF.mem_support_pure_iff ..).1 e
    exact mem_bytes.1 hb
  case gen => trivial
  case finalize =>
    cases (PMF.mem_support_pure_iff ..).1 ho
    simp only [Choosy]
    split <;> rfl
  all_goals cases (PMF.mem_support_pure_iff ..).1 ho; first | rfl | trivial

/-- Selective failure: one enrolment and one changed response show the password, under every hash function that gives the
two passwords two inputs. -/
theorem refusal_shows {w₀ w₁ : Bytes} (ne : inp f w₀ ≠ inp f w₁) (b : Bool) :
    (oblivious (fun _ => some ⟨true, 0, 0, 1⟩) b).play (choosy (inp f w₀)) hard
      (Script.adv (choosy (inp f w₀)) hard (M := fixed (R := H) f) (Script.op (.load [] []) >>= fun _ =>
        Script.op (RG := Blind.Ans) (.enrol cfg₀ ([], []) (w₀, w₁) (zeros, zeros)) >>= fun _ =>
        Script.op (RG := Blind.Ans) (.finish 0 [1]) >>= fun r => pure r.isOk)) = PMF.pure b := by
  have B : Base (Choosy (inp f w₀) f hard) (G f) hard := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine play_pure (choosy_obeys _) (I := fun s => ∃ d : Bytes, d.length = 32 ∧ s = ({ decoy := d } : Back Unit Bytes))
    (.query _ _ fun d l => .pure _ ⟨d, l, rfl⟩) ?_
  rintro _ ⟨d, ld, rfl⟩
  refine (Runs.step (Ψ := (· = (true, ({ decoy := d, shop := { keys := [([], ())] } } : Back Unit Bytes))))
    (.query _ _ (by rintro _ rfl; exact .pure _ rfl))).bind ?_
  rintro _ _ ⟨⟩
  generalize hx : inp f (Back.pick b (w₀, w₁)) = x
  refine (Runs.step (Ψ := fun o : _ × Back Unit Bytes => ∃ h e a w : Bytes, h.length = 32 ∧ o.2.shop.jobs =
    [some ⟨⟨a, x, tagOf h, ⟨[], h, costs, e⟩, [(x, 1)]⟩, w, .inl zeros⟩]) ?_).bind ?_
  · have : Back.pick b (zeros, zeros) = zeros := by cases b <;> rfl
    refine Always.bind (Φ := fun o => ∃ h e a w : Bytes, h.length = 32 ∧ o.2.jobs =
      [some ⟨⟨a, x, tagOf h, ⟨[], h, costs, e⟩, [(x, 1)]⟩, w, .inl zeros⟩]) ?_ fun _ e => .pure _ e
    rw [this]
    refine Always.bind (Ok.step (a := { web₀ [] () with decoy := d }) (.step (.check (by simp [cfg₀, ld]; rfl))
      (.step (.need (a := ([], ())) rfl) (.pure rfl))) (Ψ := fun o => ∃ h e a w : Bytes, h.length = 32 ∧
        o.2 = ⟨⟨a, x, tagOf h, ⟨[], h, costs, e⟩, [(x, 1)]⟩, w, .inl zeros⟩) ?_) ?_
    · refine .step (.check rfl) (Ok.bind (Φ := fun o => ∃ h e a : Bytes, h.length = 32 ∧
        o.2 = (⟨a, x, tagOf h, ⟨[], h, costs, e⟩, [(x, 1)]⟩, zeros)) ?_ ?_)
      · refine .step (.pure rfl) ((B.rand' 32).bind fun h lh => .step (a := 1) (.step (.need rfl) (.pure rfl)) (.step (B.hash ..) ?_))
        refine .step (a := (_, _)) (.step (.need (a := ()) rfl) (.step (.lift (tag_of lh)) (.step (.lift (a := [0]) rfl)
          (.step (a := [(put32 [], x, 1)]) ?_ (.pure rfl))))) (.pure ⟨h, _, _, lh, by subst hx; rfl⟩)
        simp only [List.replicate, List.mapM_cons, List.mapM_nil]
        refine .step (a := (put32 [], x, 1)) ?_ (.step (.pure rfl) (.pure rfl))
        refine .step (.need rfl) ((Ok.call _).bind fun r z => ?_)
        cases (z : r = _)
        exact .step (.need rfl) (.step (.check rfl) (.pure (hx ▸ rfl)))
      · rintro ⟨_, _⟩ ⟨h, e, a, l, rfl⟩
        exact .pure ⟨h, e, a, _, l, rfl⟩
    · rintro _ ⟨⟨_, _⟩, rfl, h, e, a, w, l, rfl⟩
      exact .pure _ ⟨h, e, a, w, l, rfl⟩
  rintro _ s ⟨h, e, a, w, l, j⟩
  refine (Runs.step (Ψ := fun o : Except Err Unit × _ => o.1.isOk = b) ?_).bind fun _ _ e => .pure e
  refine Always.bind (Φ := fun o => o.1.isOk = b) ?_ (by rintro ⟨_ | _, _⟩ e <;> exact .pure _ e)
  simp only [Shop.step, show s.shop.jobs = _ from j, List.getElem?_cons_zero, Option.join_some]
  refine Always.bind (Φ := fun r => r.isOk = b) ?_ fun _ e => .pure _ e
  cases b
  · refine .query _ _ fun r z => ?_
    cases z.trans (if_pos ⟨by decide, hx.symm⟩)
    exact .pure _ rfl
  · refine Always.mono (Ok.step (.step (a := [0]) ?_ (B.rw ..)) ((B.enclose _ _ rfl).bind (Ψ := fun _ => True) fun _ _ =>
      (Ok.lift rfl).mono fun _ _ => trivial)) (by rintro _ ⟨_, rfl, -⟩; rfl)
    refine .step (a := ([[0]], [])) ?_ (.step (.need rfl) (.step (.check (by simp)) (.pure rfl)))
    refine .step (.check rfl) ((Ok.call _).bind fun r z => ?_)
    cases z.trans (if_neg fun y => ne (hx.trans y.2).symm)
    exact .step (.need rfl) (.step (.pure rfl) (.pure rfl))

/-! ### Binding -/

/-- A record is stored for the name `[]` and the password `[]`, and checked for `a` and `w`. -/
def twice (a w : Bytes) : Trick Unit :=
  run (.load [] []) >>= fun _ => run (.enrol cfg₀ [] [] zeros) >>= fun _ => run (.finish 0 [0]) >>= fun r =>
    run (.verify cfg₀ a w r.toOption) >>= fun _ => run (.finish 1 [0]) >>= fun _ => pure ()

/-- One record for two passwords or two names, if rw ignores the input and the tag its context. -/
theorem twice_opens (E : Echo 5 (G f)) {a w : Bytes} (ne : a ≠ [] ∨ w ≠ []) :
    (binding (sh shw f hard)).play (toy shw some) hard (Script.adv (toy shw some) hard (M := fixed (R := H) f) (twice a w)) =
      PMF.pure true := by
  refine (play_from (s := ({} : Shop Unit Unit)) rfl _).trans (from_eq (toy_obeys _ _ _ _) ((Runs.step load_toy).bind ?_))
  rintro _ _ ⟨⟩
  refine (Runs.step (enrol_any (d := List.replicate 32 0) rfl rfl [] [] (k := zeros) rfl)).bind ?_
  rintro _ _ ⟨h, e, l, rfl⟩
  refine (Runs.step (g := binding _) (store_any (j := 0) (a := []) (w := []) (h := h) (e := e) (k := zeros) rfl (by rfl))).bind ?_
  rintro _ _ ⟨n, ln, ⟨⟩⟩
  have le : (sealedBy f hard h [] [] zeros n).length = num(64 + digestBytes) := length_env rfl ln
  refine (Runs.step (check_any (d := List.replicate 32 0) rfl rfl a w l le)).bind ?_
  rintro _ _ ⟨⟩
  refine (Runs.step (g := binding _) (close_any (j := 1) (a := a) (w := w) (h := h) (e := sealedBy f hard h [] [] zeros n)
    (r := recOf [] h (sealedBy f hard h [] [] zeros n)) 0 (by rfl))).bind fun r s ⟨x, y⟩ => .pure ?_
  have : ∃ k, r = .ok k := by
    refine ⟨_, x.trans (if_pos ⟨le, ?_⟩)⟩
    rw [E.tag, sealedBy, encloseF, List.drop_left' (by simp [ln, zeros]), E.tag, rwF, rwF, E.rw, E.rw]; rfl
  obtain ⟨k, rfl⟩ := this
  have y : Shop.log s = _ := y k rfl
  simp only [binding, rogue, y]
  refine List.any_eq_true.2 ⟨_, .head _, decide_eq_true (.inr ⟨_, .tail _ (.head _), rfl, fun z => ?_⟩)⟩
  cases z; simp at ne

theorem pw_service_wins : type_of% @name_shows ∧ type_of% @rename_shows ∧ type_of% @try_shows ∧ type_of% @verdict_shows ∧
    type_of% @key_shows ∧ type_of% @refusal_shows ∧ type_of% @twice_opens ∧ type_of% @exists_echo :=
  ⟨@name_shows, @rename_shows, @try_shows, @verdict_shows, @key_shows, @refusal_shows, @twice_opens, @exists_echo⟩

end Sylvanite.Pw.Harden
