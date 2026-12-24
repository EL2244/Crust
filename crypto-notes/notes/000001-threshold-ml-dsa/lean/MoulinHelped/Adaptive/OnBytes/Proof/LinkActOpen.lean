-- Counterpart under static corruption: `MoulinHelped.Proof.LinkActOpen`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActRest
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActBase
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepKeyed
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking.Keep.Act
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l : Link G} {j : Party G} {t : Task G}

namespace Act
theorem inv_started (i : Inv k g s σ) {y} (d : Does k g (.start j t) σ y σ') : Inv k g s σ' ∧ Grows s σ s σ' ∧ σ'.1.2 = σ.1.2 ∧
    σ'.2.firsts = σ.2.firsts ∧ σ'.2.seconds = σ.2.seconds ∧ lt σ' = lt σ ∧ σ'.2.wides = σ.2.wides ∧ fl σ' = fl σ ∧ (y = .quiet ∨ y = .sent {} ∧
      wd σ' = (wd σ).begun Task.plan j t ∧ t.Ok ∧ j ∈ t.parties ∪ t.receivers ∧ j ∉ fl σ) := by
  obtain ⟨⟨d1, d2⟩, d3⟩ := d
  have n := note_calm (x := .start j t) (y := y) i.1.calm trivial trivial
  rcases σ' with ⟨⟨z', u⟩, μ⟩; obtain rfl : u = σ.1.2 := d1; obtain rfl := d3
  rcases moves_start d2 with ⟨rfl, e⟩ | ⟨rfl, e, a, b⟩ <;> obtain rfl : z' = _ := e
  · have h : Grows s σ s (σ.1, σ.2.note σ.1.1 σ.1.2.1 (.start j t) .quiet) := { Grows.refl s σ with }
    exact ⟨⟨i.1.grow h ⟨i.1.calm.1, n⟩, fun l m => (i.2 l m).mono i.1 h (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ => rfl⟩, h, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  · have old {e : ℕ} {a} (m : (wd σ).runs[e]? = some a) : ((wd σ).begun Task.plan j t).runs[e]? = some a :=
      get_of_prefix (List.prefix_append ..) m
    have h : Grows s σ s (({ σ.1.1 with w := (wd σ).begun Task.plan j t }, σ.1.2), σ.2.note σ.1.1 σ.1.2.1 (.start j t) (.sent {})) :=
      { Grows.refl s σ with runs := fun _ a m => ⟨a, old m, rfl, rfl, fun _ u => u⟩ }
    refine ⟨⟨i.1.grow h ⟨i.1.calm.1, n⟩, fun l m => (i.2 l m).mono i.1 h (fun e he o => ⟨?_, rfl⟩) fun _ _ => rfl⟩, h, rfl, rfl, rfl, rfl, rfl, rfl,
      .inr ⟨rfl, rfl, a, b⟩⟩
    have := (i.2 l m).2; simp only [he, Sum.elim_inl] at this
    obtain ⟨a, ma, -⟩ := this.2.2 o; exact (old ma).trans ma.symm
variable (k) in
def Capped (σ : Mach G) (o i : Party G) (x : Bytes × ℕ) : Prop := x.1.length = 1568 ∧ (i ∈ fl σ ∧ (∃ b, (sh σ).kems[x.2]? = some (.inr b)) ∨
  ∃ a, (sh σ).kems[x.2]? = some (.inl a) ∧ (sh σ).cts[a]? = some (k.host i, x.1) ∧ (sh σ).caps[a]? = some (o, []))
theorem Capped.mono {s'} (h : Grows s σ s' σ') {o i x} (u : Capped k σ o i x) : Capped k σ' o i x :=
  ⟨u.1, u.2.imp (fun x => ⟨h.fallen x.1, x.2.imp fun _ => get_of_prefix h.kems⟩)
    (·.imp fun _ x => ⟨get_of_prefix h.kems x.1, get_of_prefix h.cts x.2.1, get_of_prefix h.caps x.2.2⟩)⟩
theorem ok_caps (i : Inv k g s σ) {o} (ow : (sh σ).owner = some o) (L : List (Party G)) (key : Party G → Bytes) {f : Party G → W G (Party G × Bytes × ℕ)}
    (hf : ∀ i, f i = need' (k.K.key (key i)) >>= fun _ => down (.sec (.enc (if i ∈ s.fallen then .inr (key i) else .inl (k.host i)))) >>=
      fun x => Option.elim x failure fun y => pure (i, y)) : Ok k g (L.mapM f) s σ fun out s' σ' => s' = s ∧ Still k g s σ σ' ∧ Same σ σ' ∧
      (sh σ').owner = some o ∧ (∀ i ∈ L, Capped k σ' o i ((out.lookup i).getD ([], 0)) ∧ (sh σ).kems.length ≤ ((out.lookup i).getD ([], 0)).2) ∧
      ∀ i ∈ L, ∀ i' ∈ L, ((out.lookup i).getD ([], 0)).2 = ((out.lookup i').getD ([], 0)).2 → i = i' := by
  refine ok_mono (ok_mapM (fun done s' σ' => s' = s ∧ Still k g s σ σ' ∧ Same σ σ' ∧
      (sh σ').owner = some o ∧ (∀ p ∈ done, p.2.1 = p.1 ∧ Capped k σ' o p.1 p.2.2 ∧ (sh σ).kems.length ≤ p.2.2.2 ∧ p.2.2.2 < (sh σ').kems.length) ∧
      ∀ p ∈ done, ∀ q ∈ done, p.2.2.2 = q.2.2.2 → p.1 = q.1) L ?_ ⟨rfl, .refl i, ⟨rfl, rfl, rfl, rfl⟩, ow, by simp, by simp⟩) ?_
  · rintro done x rest s' σ₁ - ⟨e₀, r, sm, ow₁, pd, inj⟩; subst s'; rw [hf]
    refine ok_need r.inv fun _ => ok_then (ok_and (ok_enc r.inv _) (same_enc r.inv _)) ?_
    rintro y s' σ₂ - ⟨⟨e₀, r', -, -, u⟩, sm', ow₂, cp⟩; subst s'
    rcases y with _ | y
    · exact ok_fail fun _ => r'.inv
    obtain ⟨u1, u2, u3, u4⟩ := u y rfl
    have le := r.grows.kems.length_le
    refine ok_pure fun _ => ⟨rfl, r.trans r', sm.trans sm', ow₂.trans ow₁, fun p m => ?_, fun p m q m' e => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨a, b, c, d⟩ := pd p m; exact ⟨a, b.mono r'.grows, c, d.trans_le r'.grows.kems.length_le⟩
      · obtain rfl := List.mem_singleton.1 m
        refine ⟨rfl, ⟨u1, ?_⟩, by simp only; omega, u3⟩
        by_cases c : x ∈ s.fallen
        · rw [if_pos c] at u4; exact .inl ⟨r'.inv.1.fell.wire ▸ c, u4⟩
        · obtain ⟨o', e1, e2⟩ := cp y rfl _ (if_neg c)
          obtain rfl : o' = o := Option.some.inj (e1.symm.trans ow₁)
          exact .inr ⟨_, e2⟩
    · rcases List.mem_append.1 m with m | m <;> rcases List.mem_append.1 m' with m' | m'
      · exact inj p m q m' e
      · obtain rfl := List.mem_singleton.1 m'; have := (pd p m).2.2.2; simp only at e; omega
      · obtain rfl := List.mem_singleton.1 m; have := (pd q m').2.2.2; simp only at e; omega
      · rw [List.mem_singleton.1 m, List.mem_singleton.1 m']
  · rintro out s' σ₁ - ⟨len, e₀, r, sm, ow₁, pd, inj⟩
    have get (x) (m : x ∈ L) : (x, x, (out.lookup x).getD ([], 0)) ∈ L.zip out := by
      obtain ⟨a, b⟩ := lookup_zip id len (fun q m => (pd q m).1) x
      obtain ⟨v, hv⟩ := b (by simpa using m); obtain ⟨z, mz, rfl⟩ := a v hv
      rw [hv]; exact mz
    exact ⟨e₀, r, sm, ow₁, fun x m => ⟨(pd _ (get x m)).2.1, (pd _ (get x m)).2.2.1⟩, fun x m x' m' e => inj _ (get x m) _ (get x' m') e⟩
theorem ok_seeds (i : Inv k g s σ) (n : ℕ) : Ok k g ((List.range n).mapM fun _ => down (.sec .seed)) s σ fun out s' σ' =>
    s' = s ∧ Still k g s σ σ' ∧ Same σ σ' ∧ out.length = n ∧ out.Nodup ∧ ∀ c ∈ out, c ∈ σ'.2.seeded ∧ (sh σ).names.length ≤ c ∧
      (sh σ').namesOf[c]? = some (sh σ).owner := by
  refine ok_mono (ok_mapM (fun done s' σ' => s' = s ∧ Still k g s σ σ' ∧ Same σ σ' ∧ (sh σ').owner = (sh σ).owner ∧ (done.map (·.2)).Nodup ∧
      ∀ c ∈ done.map (·.2), c ∈ σ'.2.seeded ∧ (sh σ).names.length ≤ c ∧ c < (sh σ').names.length ∧ (sh σ').namesOf[c]? = some (sh σ).owner) _ ?_
    ⟨rfl, .refl i, ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp, by simp⟩) ?_
  · rintro done x rest s' σ₁ - ⟨e₀, r, sm, ow, nd, pd⟩; subst s'
    refine ok_mono (ok_seed r.inv) ?_
    rintro y s' σ₂ - ⟨e₀, r', sm', rfl, u1, u2, u3, -, u4⟩
    rw [List.map_append, List.map_singleton]
    refine ⟨e₀, r.trans r', sm.trans sm', u4.trans ow, List.nodup_append.2 ⟨nd, List.nodup_singleton _, fun a m b m' => ?_⟩, fun c m => ?_⟩
    · rw [List.mem_singleton.1 m']; exact (pd a m).2.2.1.ne
    · rcases List.mem_append.1 m with m | m
      · exact ⟨r'.grows.seeded (pd c m).1, (pd c m).2.1, (pd c m).2.2.1.trans_le r'.grows.names.length_le,
          get_of_prefix r'.grows.namesOf (pd c m).2.2.2⟩
      · rw [List.mem_singleton.1 m]; exact ⟨u1, r.grows.names.length_le, u2, ow ▸ u3⟩
  · rintro out s' σ₁ - ⟨len, e₀, r, sm, -, nd, pd⟩
    rw [List.map_snd_zip len.le] at nd pd
    exact ⟨e₀, r, sm, by simpa using len, nd, fun c m => ⟨(pd c m).1, (pd c m).2.1, (pd c m).2.2.2⟩⟩
theorem inv_joined (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (i' : Inv k g s σ') (h : Grows s σ s σ') (sm : Same σ σ')
    (f : σ'.2.firsts = σ.2.firsts) (e : σ'.2.seconds = σ.2.seconds) (w : wd σ' = (wd σ).begun Task.plan l.party l.task) (z : lt σ' = lt σ)
    (first : l.first = (wd σ).runs.length) (at' : l.runBelow = .inl l.first) (zero : l.n = 0 ∧ l.attempts = 0 ∧ l.start = 0 ∧ (l.live = 0 ∧ l.fast = false) ∧ l.ditherSalt = [])
    (pd : σ'.2.pads = σ.2.pads)
    (made : Made k s σ' (stat l)) (inh : Inherits s l) (fresh : integer l.nonce ∉ σ.2.seen) (far : ∀ o ∈ origins s, Unlike l o ∧ Unlike o l)
    (wi : σ'.2.wides = σ.2.wides) (fe : fl σ' = fl σ) (up : l.party ∉ fl σ) (nw : ∀ w ∈ σ'.2.wides, w.2.1 ∉ l.seeds) (lw : l.wide = none)
    (hp : Brief l := by exact Nat.zero_le _) (pz : l.past = [] := by exact rfl) (cz : l.ctx = [] := by exact rfl) :
    Inv k g { s with links := s.links ++ [putLink l {}] } σ' := by
  have og : orig l = l.task := orig_reads (l := l) made.reads
  have o (x) (m : x ∈ origins { s with links := s.links ++ [putLink l {}] }) : x ∈ origins s ∨ x = stat l := by
    simp only [origins, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at m
    exact m.imp_right fun u => u.trans ((back_congr (l := l) rfl).trans (congrArg stat (back_eq og)))
  have ne (x) (m : x ∈ origins s) : x.first ≠ l.first := by rw [first]; exact (i.1.first_lt m).ne
  have gr : Grows s σ { s with links := s.links ++ [putLink l {}] } σ' :=
    { h with
      origins := fun x m => by simp only [origins, List.map_append]; exact List.mem_append_left _ m
      fresh := fun x m => (o x m).imp_right fun u => by rw [u]; exact ⟨fresh, ne⟩
      replied := fun e' lt' r x m u v => (List.mem_append.1 m).elim (fun m => r x m u v) fun m => by
        rw [List.mem_singleton.1 m] at u; exact absurd (show l.first = e' from u) (by omega) }
  have md : Made k { s with links := s.links ++ [putLink l {}] } σ' (stat l) :=
    ⟨made.ok, made.seat, made.reads, made.nonce, made.run, made.seeds, made.sent, made.own, made.owner⟩
  have L := i'.1.fell
  refine ⟨i.1.grow gr i'.1.calm (fun x m => .inr (i'.1.hashes x m)) (made := fun x m => (o x m).imp_right fun u => ?_)
    (kems := .inr i'.1.kems) (edges := .inl sm.2.1) (opened := fun x m => .inl (sm.1 ▸ m)) (names := .inr i'.1.names)
    (firsts := fun _ m => .inl (f ▸ m)) (seconds := fun _ m => .inl (e ▸ m)) (tagged := fun _ m => .inl (sm.2.2.2 ▸ m))
    (zero := .inr i'.1.zero) (places := .inr (places_append i.1 fun x m u => ?_)) (pads := fun _ m => .inl (pd ▸ m))
    (brief := .inr (i.1.brief_append hp)) (seals := fun x m => .inr (i'.1.seals x m)) (sealed := fun x m => .inr (i'.1.sealed x m))
    (fell := .inr ⟨L.wire, L.bears, L.down, L.lens, L.shown, L.told, L.pairs, L.names, L.out, fun w m => ⟨(L.wides w m).1,
      fun x mx => (o x mx).elim ((L.wides w m).2.1 x) fun u => u ▸ nw w m, (L.wides w m).2.2⟩⟩),
    fun x m => (List.mem_append.1 m).elim (fun m => ?_) fun m => ?_⟩
  · rw [u]; exact ⟨md, fun x' m' => (o x' m').symm.imp_right fun m' => ⟨ne x' m', far x' m'⟩⟩
  · have := (i.2 x m).2; rw [show x.runBelow = .inl l.first from u.trans at'] at this
    exact ne _ (List.mem_map_of_mem (f := fun l => stat (back l)) m) this.1.symm
  · refine (i.2 x m).mono i.1 gr (fun e' he op => ⟨?_, by rw [e]⟩) (late := fun _ _ => by rw [z]) (wides := fun _ _ _ => by rw [wi]) (waits := fun _ _ => by rw [z]) (still := fe)
    have := (i.2 x m).2; simp only [he, Sum.elim_inl] at this
    obtain ⟨a, ma, -⟩ := this.2.2 op; rw [w, ma]; exact get_of_prefix (List.prefix_append ..) ma
  · obtain rfl := List.mem_singleton.1 m
    have none : σ'.2.seconds.lookup l.first = none := List.lookup_eq_none_iff.2 fun y m => by
      have := i.1.seconds y (e ▸ m); simp only [bne_iff_ne, ne_eq]; omega
    have none' : σ'.2.wides.lookup l.first = .none := List.lookup_eq_none_iff.2 fun w m => by
      obtain ⟨-, -, y, my, e', -⟩ := i.1.fell.wides w (wi ▸ m)
      obtain ⟨-, -, -, a, ha, -⟩ := i.1.firsts.1 y my
      have := (List.getElem?_eq_some_iff.1 ha).1; simp only [bne_iff_ne, ne_eq]; omega
    refine ⟨fun op => ⟨(putLink_hears op).1, (putLink_hears op).2, fe ▸ up⟩, ?_⟩
    rw [show (putLink l {}).runBelow = .inl l.first from at']
    refine ⟨rfl, ⟨zero.2.2.2.1, og⟩, fun _ => ⟨⟨l.party, ⟨l.task, []⟩, (⟨fun _ => .none, 0, ∅⟩, 0), [({}, {})], (l.task.plan.party l.task l.party).cont, .none⟩,
      by rw [w, first]; exact get_last .., ⟨rfl, rfl, zero.1.symm, zero.2.1, zero.2.2.1, {}, _, rfl, rfl,
      ⟨⟨0, 0, 0⟩, rfl, rfl⟩, (fa.shapes G l.task l.party ok.1 made.ok made.seat).1⟩, ?_, fun _ => ⟨inh, zero.2.2.2.2, cz⟩,
      fun n => absurd (show 1 ≤ l.n from n) (by omega), fun n => absurd (show 3 ≤ l.n from n) (by omega), by rw [none]; exact zero.2.2.2.2, ?_, lw, none', pz, fun n => absurd (show 1 ≤ l.n from n) (by omega)⟩⟩
    · show l.n < passAt l.task
      unfold passAt; split <;> first | omega | (split_ifs <;> omega)
    · rw [none]; exact iff_of_false nofun (show ¬ 2 ≤ l.n by omega)
end Act
theorem ok_rest (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) {parts keys} (rd : Reads s σ parts t)
    (inh : j ∈ t.parties ∪ t.receivers → t.Ok → Inherits s { party := j, task := t, parts := parts, runBelow := .inl 0, first := 0, keys := keys }) :
    Ok k g (openRest k s j parts t keys) s σ fun _ => Inv k g := by
  refine ok_bind (ok_mono (ok_idle (x := .count) i trivial) ?_)
  rintro c s' σ₁ - ⟨e₀, r₁, -, -, hc⟩; subst s'
  replace hc : c = (wd σ₁).runs.length := by rw [hc, wd, r₁.z]
  refine ok_bind (ok_mono (ok_does _ (by rintro ⟨_, _, ⟨⟩⟩)) ?_)
  rintro y s' σ₂ - ⟨e₀, d⟩; subst s'
  obtain ⟨i₂, h₂, a1, a2, a3, a4, a5, a6, rfl | ⟨rfl, w, tok, seat, up⟩⟩ := inv_started r₁.inv d
  · exact ok_fail fun _ => i₂
  have src {σ σ' : Mach G} {h} (e : sh σ' = { sh σ with owner := some h }) (e' : lg σ' = lg σ) : Same σ σ' ∧ (sh σ').owner = some h := by
    unfold Same; rw [e]; exact ⟨⟨e', rfl, rfl, rfl⟩, rfl⟩
  refine ok_bind (ok_mono (ok_source i₂ _) ?_)
  rintro _ s' σ₃ - ⟨e₀, r₃, z₃, z₃', -⟩; subst s'
  refine ok_bind (ok_mono (ok_caps r₃.inv (src z₃ z₃').2 _ (fun i => ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (4 + 1568 * (G.point i - 1))).take 1568)
    fun i => congrArg (bind _) (funext fun _ => congrArg (bind _) (funext fun x => by cases x <;> rfl))) ?_)
  rintro sent s' σ₄ - ⟨e₀, r₄, sm₄, ow₄, cp, inj⟩; subst s'
  refine ok_ite (c := t.attempts = 0) (p := down (.sec (.source (k.host j)))) (q := pure ())
    (P := fun _ s' σ' => s' = s ∧ Still k g s σ₄ σ' ∧ Same σ₄ σ' ∧ (sh σ').owner = some (k.host j)) ?_ ?_
  · split_ifs
    exacts [ok_mono (ok_source r₄.inv _) fun _ _ _ _ r => ⟨r.1, r.2.1, src r.2.2.1 r.2.2.2.1⟩,
      ok_pure fun _ => ⟨rfl, .refl r₄.inv, ⟨rfl, rfl, rfl, rfl⟩, ow₄⟩]
  rintro _ s' σ₅ - ⟨e₀, r₅, z₅, ow₅⟩; subst s'
  refine ok_bind (ok_mono (ok_nonce r₅.inv) ?_)
  rintro nonce s' σ₆ - ⟨e₀, r₆, z₆, n1, n2, n3⟩; subst s'
  refine ok_bind (ok_mono (ok_seeds r₆.inv _) ?_)
  rintro seeds s' σ₇ - ⟨e₀, r₇, sm₇, s1, s2, s3⟩; subst s'
  have r := (((r₃.trans r₄).trans r₅).trans r₆).trans r₇
  have h₅ := h₂.trans ((r₃.trans r₄).trans r₅).grows
  have sm : Same σ₁ σ₇ := by
    refine Same.trans ?_ ((((src z₃ z₃').1.trans sm₄).trans z₅).trans ((same_of z₆).trans sm₇))
    unfold Same lg sh; rw [a1]; exact ⟨rfl, rfl, rfl, rfl⟩
  let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys, nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
  have w₇ : wd σ₇ = (wd σ₁).begun Task.plan j t := by rw [← w, wd, r.z]
  refine ok_modify (ok_put_sent (l := l) ?_ (.inl ⟨rfl, rfl⟩) (Nat.zero_le _))
  simp only [set_last]
  refine inv_joined (l := l) fa ok r₁.inv r.inv (h₂.trans r.grows) sm (r.firsts.trans a2) (r.seconds.trans a3) w₇ (by rw [← a4, lt, r.z]) hc rfl
    ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ (r.pads.trans (note_pads d rfl)) ⟨tok, seat, (rd.mono r₁.grows).mono (h₂.trans r.grows), ⟨n1, r₇.grows.seen n3⟩,
      ⟨_, by rw [w₇, show (stat l).first = _ from hc]; exact get_last .., rfl, rfl⟩, ⟨s2, fun x m => (s3 x m).1, s1⟩,
      fun x m => (cp x m).1.mono ((r₅.trans r₆).trans r₇).grows, inj, fun x m => ?_⟩ (inh seat tok) (fun u => n2 (h₅.seen u)) (fun o mo => ?_)
    (r.wides.trans a5) (r.fl.trans a6) up (fun w m u => ?_) rfl
  · have := (s3 x m).2.2; rwa [show (sh σ₆).owner = some (k.host j) by unfold sh; rw [z₆]; exact ow₅] at this
  swap
  · exact absurd (r₆.inv.1.names.2 _ (r₆.inv.1.fell.wides w (r₇.wides ▸ m)).1) (not_lt.2 (s3 _ u).2.1)
  have M := (r₆.inv.1.made o mo).1
  have M₃ := (r₃.inv.1.made o mo).1
  have u1 : nonce ≠ o.nonce := fun e => n2 (e ▸ (r₅.inv.1.made o mo).1.nonce.2)
  have u2 (x) (m : x ∈ seeds) (m' : x ∈ o.seeds) : False := absurd (r₆.inv.1.names.2 x (M.seeds.2.1 m')) (not_lt.2 (s3 x m).2.1)
  have u3 (x) (m : x ∈ targets l) (x') (m' : x' ∈ targets o) : (l.sent x).2 ≠ (o.sent x').2 := by
    have a := (cp x m).2
    have b : (o.sent x').2 < (sh σ₃).kems.length := by
      rcases (M₃.sent x' m').2 with ⟨-, _, u⟩ | ⟨_, u, -⟩ <;> exact (List.getElem?_eq_some_iff.1 u).1
    exact fun e => absurd (e ▸ a) (not_le.2 b)
  exact ⟨⟨u1, u2, u3⟩, u1.symm, fun x m' m => u2 x m m', fun x' m' x m => (u3 x m x' m').symm⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
