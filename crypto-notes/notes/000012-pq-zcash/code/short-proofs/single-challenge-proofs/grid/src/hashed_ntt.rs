// threads (env TH, default 1), and the NTT fused with hashing; part of module field16
pub fn nth()->usize{std::env::var("TH").map_or(1,|s|s.parse().unwrap())}
#[derive(Clone,Copy)] pub struct P<T>(pub *mut T);unsafe impl<T> Send for P<T>{}unsafe impl<T> Sync for P<T>{}impl<T> P<T>{#[inline(always)] pub fn g(&self)->*mut T{self.0}}
pub fn par(f:impl Fn(usize,usize)+Sync){let n=nth();if n==1{return f(0,1)}std::thread::scope(|s|for i in 0..n{let f=&f;s.spawn(move||f(i,n));})}
#[inline(never)] unsafe fn abs(a:&mut[V;25],mut p:*const V,n:usize){let mut b=*a;for _ in 0..n{for i in 0..17{b[i]=x2(b[i],*p.add(i))}kp8(&mut b,12);p=p.add(17)}for i in 0..17{b[i]=x2(b[i],*p.add(i))}*a=b}
#[inline(never)] fn kp12(a:&mut[V;25]){let mut b=*a;kp8(&mut b,12);*a=b}
#[inline(always)] unsafe fn tr8(p:*const V,s:usize)->[V;8]{let r:[V;8]=std::array::from_fn(|i|*p.add(i*s));let t:[V;8]=std::array::from_fn(|i|if i&1==0{_mm512_unpacklo_epi64(r[i],r[i+1])}else{_mm512_unpackhi_epi64(r[i-1],r[i])});let mut o=r;
 for h in 0..2{let(a,b,c,d)=(_mm512_shuffle_i64x2::<0x88>(t[h],t[h+2]),_mm512_shuffle_i64x2::<0xdd>(t[h],t[h+2]),_mm512_shuffle_i64x2::<0x88>(t[h+4],t[h+6]),_mm512_shuffle_i64x2::<0xdd>(t[h+4],t[h+6]));
  o[h]=_mm512_shuffle_i64x2::<0x88>(a,c);o[h+2]=_mm512_shuffle_i64x2::<0x88>(b,d);o[h+4]=_mm512_shuffle_i64x2::<0xdd>(a,c);o[h+6]=_mm512_shuffle_i64x2::<0xdd>(b,d)}o}
/// NTT fused with TurboSHAKE of every point in [b0,end): vectors [ov.0,ov.0+ov.1) come from ov.2; points [kp.0,kp.1) are stored; mk() makes the per-thread sink f(point, states of 8 points)
pub fn ntth<G:FnMut(usize,&[V;25])>(src:&Mat,b0:usize,end:usize,dom:u8,ov:(usize,usize,&[V]),kp:(usize,usize,&mut[V]),mk:impl Fn()->G+Sync){let(w,n)=(src.w,src.n);let l=(n.next_power_of_two().trailing_zeros()as usize).clamp(6,10);assert!(n<=4<<l);let n1=l-6;let ne=n.div_ceil(64).max(1<<n1);
 let mut s=vec![vz();64*ne*w+256];let sp=P(s.as_mut_ptr());par(|i,t|for x in(i..n).step_by(t){for g in(0..w).step_by(4){let cw=4.min(w-g);unsafe{cp(sp.g().add(g*64*ne+(x%64*ne+x/64)*cw),src.d.as_ptr().add(x*w+g),cw)}}});let(k0,k1,kq)=(kp.0,kp.1,P(kp.2.as_mut_ptr()));let lo=if k1>k0{k0.min(b0)}else{b0};let s=&s;
 par(|ti,nt|unsafe{let k=kt();let mut f=mk();let(mut tb,mut t,mut tw,mut m,mut st)=([[vz();2];64],[vz();64],vec![[[vz();2];64];1<<n1],vec![vz();260<<n1],vec![[vz();25];8<<n1]);
  for c in((lo>>l)+ti..end.div_ceil(1<<l)).step_by(nt){let base=c<<l;twt(k,&mut tb,n1,6,base);let(a,b)=(k.om[base>>l],k.om[base>>(l+1)]);let hc=[Cm::raw(k,a),Cm::raw(k,b),Cm::raw(k,km(a,b))];for e in 0..1<<n1{twt(k,&mut tw[e],6,0,base+64*e)}st.fill([vz();25]);let mut off=0;
   for g in(0..w).step_by(4){let cw=4.min(w-g);let c0=cw<<n1;for j in 0..64{let q=&s[g*64*ne+j*ne*cw..][..ne*cw];for e in 0..1<<n1{cp(t.as_mut_ptr().add(e*cw),q.as_ptr().add(e*cw),cw)}
     for(h,r)in q[c0..].chunks(c0).enumerate(){let c=Cm::of(&hc[h]);for(o,z)in t.chunks_exact_mut(2).zip(r.chunks_exact(2)){(o[0],o[1])=c.ma(o[0],o[1],z[0],z[1])}}
     lv6(&tb,n1,cw,t.as_mut_ptr());for e in 0..1<<n1{cp(m.as_mut_ptr().add(260*e+j*cw),t.as_ptr().add(e*cw),cw)}}
    let mut bf_=[vz();51];let nx=s.as_ptr().wrapping_add((g+4)*64*ne);let pf=(256*ne)>>(n1+3);
    for e in 0..1<<n1{let x=base+64*e;if x<lo||x>=end{continue}let p=m.as_mut_ptr().add(260*e);lv6(&tw[e],6,cw,p);for i in g.max(ov.0)..(g+cw).min(ov.0+ov.1){for j in 0..64{*p.add(j*cw+i-g)=ov.2[(x+j)*ov.1+i-ov.0]}}
     if x>=k0&&x<k1{for j in 0..64{cp(kq.g().add((x-k0+j)*w+g),p.add(j*cw),cw)}}if x<b0{continue}
     for o in 0..8{for i in 0..pf{_mm_prefetch::<_MM_HINT_T1>(nx.wrapping_add((8*e+o)*pf+i) as *const _)}let a=&mut st[8*e+o];let u=(off+8*cw)%17;for i in 0..cw{*(bf_.as_mut_ptr().add(off+8*i) as *mut [V;8])=tr8(p.add(8*o*cw+i),cw)}abs(a,bf_.as_ptr(),(off+8*cw)/17);
      if g+cw==w{a[u]=x2(a[u],_mm512_set1_epi64(dom as i64));a[16]=x2(a[16],_mm512_set1_epi64((0x80u64<<56)as i64));kp12(a);f(x+8*o,a)}}}off=(off+8*cw)%17}}})}
