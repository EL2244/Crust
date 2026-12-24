//! micro: times field products, hashing and transforms
use prover::{field::*, hash::*, pcs::*}; use std::time::Instant;
fn main(){ let best=|f:&dyn Fn()|{let mut b=1e9f64; for _ in 0..7{let t=Instant::now(); f(); b=b.min(t.elapsed().as_secs_f64());} b};
 let v:Vec<F>=prg(&[1;4],0,3<<12).chunks(3).map(|c|F([c[0],c[1],c[2]])).collect();
 println!("fmul ns {:.2}", best(&||{let mut o=v.clone(); for r in 0..100{ for x in o.iter_mut(){*x=*x*v[r];}} std::hint::black_box(o);})*1e9/409600.);
 println!("hash16 ns/call {:.2}", best(&||{std::hint::black_box(prg(&[1;4],0,1<<20));})*1e9/(1<<17) as f64);
 for (w,m) in [(28,14),(53,13),(56,8),(48,9)]{ let s=prg(&[2;4],0,(w<<m)+8); let d=vec![0u64;(w<<m)+16];
  println!("ntt w{} m{} ns/bfly {:.2}",w,m,best(&||unsafe{ntt(d.as_ptr() as *mut u64,s.as_ptr(),w,m,5<<m,!0,w<<m)})*1e9/((w*m<<m)/2) as f64);
  let tn=tensor(12345,m); println!(" column ns/word {:.2} tensor {:.2}",best(&||{std::hint::black_box(columns(&s,w,&[&tn[..]],1<<m));})*1e9/(w<<m) as f64, best(&||{std::hint::black_box(tensor(12345,m));})*1e9/(1<<m) as f64);}
}
